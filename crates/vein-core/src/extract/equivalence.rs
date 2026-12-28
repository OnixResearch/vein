//! Scope-aware strict alpha-equivalence checking for top-level functions.
//!
//! Two functions are strictly alpha-equivalent when their bodies are token-for-token
//! identical after every *bound* identifier is replaced by a positional tag:
//! parameters become `$arg{N}` and every local binding site (`let`, closure parameters,
//! `for` patterns, `match` arms, `if let` / `while let`) receives a fresh `$local{N}` tag.
//! Uses are resolved through a lexical scope stack, so shadowed bindings inside blocks,
//! closures, and match arms resolve to the innermost binding, while free identifiers
//! (functions, constants, types, fields, methods) keep their literal names.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, Ident, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::Visit;

use super::resolve::PatternEnv;
use crate::macro_ast::{FormatMacroArg, ParsedMacroBody, parse_known_macro};
use crate::normalize::{
    PrimitiveConstMap, PrimitiveConstScope, canonicalize_fn_block, is_signed_int_type,
    strip_parens_expr,
};
use crate::scope::ConstScope;
use crate::semantic::pat_idents;

/// Outcome of comparing two candidate functions for safe mechanical delegation.
pub(super) enum EquivalenceCheck {
    StrictMatch,
    LiteralOnlyDivergence(Vec<(String, String)>),
    NotEquivalent(String),
}

/// Extract `(name, type)` pairs for simple identifier parameters, rejecting receivers
/// and destructuring patterns that cannot be forwarded verbatim.
pub(super) fn extract_simple_params(sig: &syn::Signature) -> Result<Vec<(String, String)>, String> {
    let mut params = Vec::new();
    for input in &sig.inputs {
        match input {
            syn::FnArg::Receiver(_) => {
                return Err("function takes a `self` receiver".to_owned());
            }
            syn::FnArg::Typed(pat_ty) => {
                let syn::Pat::Ident(pat_ident) = pat_ty.pat.as_ref() else {
                    return Err("parameter uses a destructuring pattern".to_owned());
                };
                if pat_ident.by_ref.is_some() || pat_ident.subpat.is_some() {
                    return Err("parameter uses `ref` or `@` subpattern".to_owned());
                }
                params.push((
                    pat_ident.ident.to_string(),
                    pat_ty.ty.to_token_stream().to_string(),
                ));
            }
        }
    }
    Ok(params)
}

/// Whether any parameter type uses `impl Trait` (which forbids explicit turbofish calls).
pub(super) fn has_impl_trait_in_inputs(sig: &syn::Signature) -> bool {
    struct ImplTraitFinder(bool);
    impl<'ast> Visit<'ast> for ImplTraitFinder {
        fn visit_type_impl_trait(&mut self, _: &'ast syn::TypeImplTrait) {
            self.0 = true;
        }
    }
    let mut finder = ImplTraitFinder(false);
    for input in &sig.inputs {
        finder.visit_fn_arg(input);
    }
    finder.0
}

fn non_doc_attrs(attrs: &[syn::Attribute]) -> Vec<String> {
    attrs
        .iter()
        .filter(|a| !a.path().is_ident("doc"))
        .map(|a| a.to_token_stream().to_string())
        .collect()
}

/// Outer attributes whose semantics are preserved by delegating to an identical clone.
/// Everything else (`test`, `no_mangle`, `export_name`, `unsafe(..)`, `cfg_attr(..)`,
/// `track_caller`, proc-macro attributes, ...) blocks automatic extraction.
const SAFE_FN_ATTRS: &[&str] = &[
    "doc",
    "inline",
    "cold",
    "must_use",
    "allow",
    "expect",
    "cfg",
    "deprecated",
];

/// Attributes that may be copied onto an extracted shared helper.
pub(super) const COPYABLE_FN_ATTRS: &[&str] = &[
    "doc", "inline", "cold", "must_use", "allow", "expect", "cfg",
];

/// Single-identifier path of an attribute, or `None` for multi-segment paths.
pub(super) fn attr_name(attr: &syn::Attribute) -> Option<String> {
    attr.path().get_ident().map(ToString::to_string)
}

fn blocked_attr(attrs: &[syn::Attribute]) -> Option<String> {
    attrs
        .iter()
        .find(|a| attr_name(a).is_none_or(|name| !SAFE_FN_ATTRS.contains(&name.as_str())))
        .map(|a| a.to_token_stream().to_string())
}

/// Macros whose expansion depends only on their (strictly compared) token input and
/// never on source location, token spelling, or the environment.
const PURE_MACROS: &[&str] = &[
    "vec",
    "format",
    "write",
    "writeln",
    "print",
    "println",
    "eprint",
    "eprintln",
    "assert",
    "assert_eq",
    "assert_ne",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "matches",
    "todo",
    "unimplemented",
    "unreachable",
    "panic",
];

pub(super) fn check_macro_path(path: &syn::Path) -> Result<(), String> {
    let segments: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let name = segments.last().map(String::as_str).unwrap_or_default();
    let std_qualified = match segments.as_slice() {
        [_] => path.leading_colon.is_none(),
        [root, _] => matches!(root.as_str(), "std" | "core" | "alloc"),
        _ => false,
    };
    if std_qualified && PURE_MACROS.contains(&name) {
        Ok(())
    } else {
        let prefix = if path.leading_colon.is_some() {
            "::"
        } else {
            ""
        };
        Err(format!(
            "body uses macro `{prefix}{}!`, which is not on the pure-macro allowlist (its expansion may depend on token spelling, location, or environment)",
            segments.join("::")
        ))
    }
}

/// Reconstruct the full macro path preceding `trees[idx]` by walking back across every
/// `::` + `Ident` segment (plus any leading `::`).
fn reconstruct_macro_path(trees: &[TokenTree], idx: usize, tail: &Ident) -> syn::Path {
    let is_colon =
        |i: usize| matches!(trees.get(i), Some(TokenTree::Punct(p)) if p.as_char() == ':');
    let mut rev_segments = vec![tail.clone()];
    let mut leading_colon = None;
    let mut pos = idx;
    while pos >= 2 && is_colon(pos - 1) && is_colon(pos - 2) {
        if pos >= 3
            && let Some(TokenTree::Ident(seg)) = trees.get(pos - 3)
        {
            rev_segments.push(seg.clone());
            pos -= 3;
        } else {
            leading_colon = Some(syn::Token![::](tail.span()));
            break;
        }
    }
    rev_segments.reverse();
    let mut segments = syn::punctuated::Punctuated::new();
    for seg in rev_segments {
        segments.push(syn::PathSegment::from(seg));
    }
    syn::Path {
        leading_colon,
        segments,
    }
}

/// Reject nested macro invocations hidden inside unparsed macro token trees.
pub(super) fn check_macro_tokens(stream: TokenStream) -> Result<(), String> {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    for (idx, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(g) => check_macro_tokens(g.stream())?,
            TokenTree::Ident(id) => {
                let bang =
                    matches!(trees.get(idx + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!');
                let group = matches!(trees.get(idx + 2), Some(TokenTree::Group(_)));
                if bang && group && !is_keyword(&id.to_string()) {
                    let path = reconstruct_macro_path(&trees, idx, id);
                    check_macro_path(&path)?;
                }
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
    Ok(())
}

/// Finds constructs whose behavior is not determined by the normalized token stream:
/// impure/location-sensitive macros, unparseable macro bodies, and identity-bearing items
/// declared in the body.
#[derive(Default)]
struct BodySafety {
    violation: Option<String>,
    body_consts: BTreeSet<String>,
}

impl BodySafety {
    fn visit_parsed_macro(&mut self, body: &ParsedMacroBody) {
        match body {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for expr in exprs {
                    self.visit_expr(expr);
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.visit_pat(pat);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
            }
            ParsedMacroBody::FormatCall { args, .. } => {
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(expr)
                        | FormatMacroArg::Named { value: expr, .. } => {
                            self.visit_expr(expr);
                        }
                    }
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for BodySafety {
    fn visit_item(&mut self, node: &'ast syn::Item) {
        let kind = match node {
            syn::Item::Fn(_) | syn::Item::Type(_) => None,
            syn::Item::Const(c) => {
                self.body_consts.insert(c.ident.to_string());
                None
            }
            syn::Item::Static(_) => Some("static"),
            syn::Item::Struct(_) => Some("struct"),
            syn::Item::Enum(_) => Some("enum"),
            syn::Item::Union(_) => Some("union"),
            syn::Item::Trait(_) | syn::Item::TraitAlias(_) => Some("trait"),
            syn::Item::Impl(_) => Some("impl"),
            syn::Item::Mod(_) => Some("mod"),
            syn::Item::Use(_) => Some("use"),
            syn::Item::ForeignMod(_) => Some("extern block"),
            syn::Item::ExternCrate(_) => Some("extern crate"),
            syn::Item::Macro(_) => Some("macro"),
            _ => Some("unsupported"),
        };
        if let Some(kind) = kind {
            self.violation.get_or_insert_with(|| {
                format!("body declares a nested `{kind}` item, whose identity is not shared by a delegating clone")
            });
            return;
        }
        syn::visit::visit_item(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if self.violation.is_some() {
            return;
        }
        if let Err(e) =
            check_macro_path(&node.path).and_then(|()| check_macro_tokens(node.tokens.clone()))
        {
            self.violation = Some(e);
            return;
        }
        match parse_known_macro(node) {
            Some(Ok(body)) => self.visit_parsed_macro(&body),
            Some(Err(e)) => self.violation = Some(e),
            None => {
                let path_str = node
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                self.violation = Some(format!(
                    "body uses macro `{path_str}!`, whose syntax is not AST-parsed for safe extraction"
                ));
            }
        }
    }
}

/// Body-level safety scan; returns the body's nested `const` names on success.
fn check_body_safety(func: &syn::ItemFn) -> Result<BTreeSet<String>, String> {
    let mut scan = BodySafety::default();
    scan.visit_block(&func.block);
    match scan.violation {
        Some(v) => Err(v),
        None => Ok(scan.body_consts),
    }
}

fn tokens_of<T: ToTokens>(node: &T) -> String {
    node.to_token_stream().to_string()
}

pub(super) fn check_signatures(left: &syn::ItemFn, right: &syn::ItemFn) -> Result<(), String> {
    if let Some(attr) = blocked_attr(&left.attrs).or_else(|| blocked_attr(&right.attrs)) {
        return Err(format!(
            "attribute `{attr}` is not on the safe-attribute allowlist (test, bench, FFI-exported, unsafe, cfg_attr, and procedural attributes are excluded from auto-delegation)"
        ));
    }
    if non_doc_attrs(&left.attrs) != non_doc_attrs(&right.attrs) {
        return Err("non-doc attributes differ between candidate functions".to_owned());
    }
    let (l, r) = (&left.sig, &right.sig);
    if l.constness.is_some() != r.constness.is_some()
        || l.asyncness.is_some() != r.asyncness.is_some()
        || l.unsafety.is_some() != r.unsafety.is_some()
        || l.variadic.is_some() != r.variadic.is_some()
        || tokens_of(&l.abi) != tokens_of(&r.abi)
    {
        return Err("function modifiers (`const`/`async`/`unsafe`/`extern`) differ".to_owned());
    }
    if tokens_of(&l.generics) != tokens_of(&r.generics)
        || tokens_of(&l.generics.where_clause) != tokens_of(&r.generics.where_clause)
    {
        return Err("generic parameters or `where` clauses differ".to_owned());
    }
    if tokens_of(&l.output) != tokens_of(&r.output) {
        return Err("return types differ".to_owned());
    }
    Ok(())
}

/// Compare two top-level functions under scope-aware strict alpha-equivalence (including
/// pure ASCII lowercase hex predicate canonicalization).
///
/// Each side carries the [`PatternEnv`] of its enclosing file so that bare pattern
/// identifiers naming visible constants are compared literally instead of being
/// alpha-renamed as fresh bindings.
pub(super) fn check_strict_alpha_equivalence(
    left: &syn::ItemFn,
    left_env: &PatternEnv,
    right: &syn::ItemFn,
    right_env: &PatternEnv,
) -> EquivalenceCheck {
    let empty_consts = PrimitiveConstMap::new();
    check_semantic_equivalence(
        left,
        left_env,
        &empty_consts,
        right,
        right_env,
        &empty_consts,
    )
}

/// Compare two top-level functions under scope-aware semantic equivalence:
/// - canonicalizes pure Rust ASCII lowercase hex predicates across idioms,
/// - safely inlines unambiguous, unshadowed same-module primitive `const` values
///   (`left_consts` / `right_consts`), and
/// - proves strict alpha-equivalence of the resulting normalized bodies.
pub(super) fn check_semantic_equivalence(
    left: &syn::ItemFn,
    left_env: &PatternEnv,
    left_consts: &PrimitiveConstMap,
    right: &syn::ItemFn,
    right_env: &PatternEnv,
    right_consts: &PrimitiveConstMap,
) -> EquivalenceCheck {
    if let Err(reason) = check_signatures(left, right) {
        return EquivalenceCheck::NotEquivalent(reason);
    }

    let left_params = match extract_simple_params(&left.sig) {
        Ok(p) => p,
        Err(e) => return EquivalenceCheck::NotEquivalent(e),
    };
    let right_params = match extract_simple_params(&right.sig) {
        Ok(p) => p,
        Err(e) => return EquivalenceCheck::NotEquivalent(e),
    };
    if left_params.len() != right_params.len() {
        return EquivalenceCheck::NotEquivalent("parameter counts differ".to_owned());
    }
    for ((_, l_ty), (_, r_ty)) in left_params.iter().zip(&right_params) {
        if l_ty != r_ty {
            return EquivalenceCheck::NotEquivalent(format!(
                "parameter types differ (`{l_ty}` vs `{r_ty}`)"
            ));
        }
    }

    let (left_env, right_env) = match (
        body_pattern_env(left, left_env),
        body_pattern_env(right, right_env),
    ) {
        (Ok(l), Ok(r)) => (l, r),
        (Err(e), _) | (_, Err(e)) => return EquivalenceCheck::NotEquivalent(e),
    };
    let left_norm = match strict_normalize_body_semantic(left, &left_env, left_consts) {
        Ok(n) => n,
        Err(e) => return EquivalenceCheck::NotEquivalent(e),
    };
    let right_norm = match strict_normalize_body_semantic(right, &right_env, right_consts) {
        Ok(n) => n,
        Err(e) => return EquivalenceCheck::NotEquivalent(e),
    };

    if left_norm.tokens_with_literals.len() == right_norm.tokens_with_literals.len()
        && (0..left_norm.tokens_with_literals.len()).all(|idx| {
            semantic_token_eq(
                &left_norm.tokens_with_literals[idx],
                left_norm.const_types_by_idx.get(&idx).copied(),
                left_norm.fixed_int_types_by_idx.get(&idx).copied(),
                &right_norm.tokens_with_literals[idx],
                right_norm.const_types_by_idx.get(&idx).copied(),
                right_norm.fixed_int_types_by_idx.get(&idx).copied(),
            )
        })
    {
        return EquivalenceCheck::StrictMatch;
    }

    if left_norm.tokens_without_literals == right_norm.tokens_without_literals {
        let diffs: Vec<(String, String)> = left_norm
            .literals
            .iter()
            .zip(&right_norm.literals)
            .filter(|(l, r)| l != r)
            .map(|(l, r)| (l.clone(), r.clone()))
            .collect();
        if !diffs.is_empty()
            && left_norm.const_types_by_idx.is_empty()
            && right_norm.const_types_by_idx.is_empty()
        {
            return EquivalenceCheck::LiteralOnlyDivergence(diffs);
        }
    }

    EquivalenceCheck::NotEquivalent(
        "free identifiers, method calls, inlined constant types, or control flow differ under strict alpha-equivalence"
            .to_owned(),
    )
}

/// Safety-check `func`'s body and extend `env` with the body's nested `const` names.
fn body_pattern_env(func: &syn::ItemFn, env: &PatternEnv) -> Result<PatternEnv, String> {
    let body_consts = check_body_safety(func)?;
    let mut env = env.clone();
    env.constants.extend(body_consts);
    Ok(env)
}

/// Rust keywords (never free names, never macro invocations).
const KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern",
    "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub",
    "ref", "return", "static", "struct", "trait", "true", "type", "unsafe", "use", "where",
    "while", "Self", "_",
];

fn is_keyword(name: &str) -> bool {
    KEYWORDS.contains(&name)
}

/// Type of an unsuffixed integer literal proven fixed by its immediate AST context
/// (e.g. comparison against `.len()` or a typed integer parameter).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct FixedIntLit {
    pub(super) ty: &'static str,
    pub(super) negated: bool,
}

fn static_int_type_name(name: &str) -> Option<&'static str> {
    match name {
        "u8" => Some("u8"),
        "u16" => Some("u16"),
        "u32" => Some("u32"),
        "u64" => Some("u64"),
        "u128" => Some("u128"),
        "usize" => Some("usize"),
        "i8" => Some("i8"),
        "i16" => Some("i16"),
        "i32" => Some("i32"),
        "i64" => Some("i64"),
        "i128" => Some("i128"),
        "isize" => Some("isize"),
        _ => None,
    }
}

fn resolved_int_literal(
    tok: &str,
    const_ty: Option<&'static str>,
    fixed_int: Option<FixedIntLit>,
) -> Option<(u128, &'static str)> {
    let raw = tok.strip_prefix("LIT:")?;
    let li = syn::parse_str::<syn::LitInt>(raw).ok()?;
    let val = li.base10_parse::<u128>().ok()?;
    if let Some(cty) = const_ty {
        return static_int_type_name(cty).map(|ty| (val, ty));
    }
    let suffix = li.suffix();
    if !suffix.is_empty() {
        return static_int_type_name(suffix).map(|ty| (val, ty));
    }
    fixed_int.map(|f| (val, f.ty))
}

/// Compare two normalized tokens while enforcing declared integer types on any inlined
/// integer `const` position.
pub(super) fn semantic_token_eq(
    l_tok: &str,
    l_const_ty: Option<&'static str>,
    l_fixed_int: Option<FixedIntLit>,
    r_tok: &str,
    r_const_ty: Option<&'static str>,
    r_fixed_int: Option<FixedIntLit>,
) -> bool {
    let l_is_inlined_int = l_const_ty.and_then(static_int_type_name).is_some()
        && l_tok
            .strip_prefix("LIT:")
            .is_some_and(|raw| syn::parse_str::<syn::LitInt>(raw).is_ok());
    let r_is_inlined_int = r_const_ty.and_then(static_int_type_name).is_some()
        && r_tok
            .strip_prefix("LIT:")
            .is_some_and(|raw| syn::parse_str::<syn::LitInt>(raw).is_ok());
    if l_is_inlined_int || r_is_inlined_int {
        let Some((l_val, l_ty)) = resolved_int_literal(l_tok, l_const_ty, l_fixed_int) else {
            return false;
        };
        let Some((r_val, r_ty)) = resolved_int_literal(r_tok, r_const_ty, r_fixed_int) else {
            return false;
        };
        return l_val == r_val && l_ty == r_ty;
    }
    l_tok == r_tok
}

/// Normalized token streams of one function body.
#[derive(Default)]
struct StrictNormalizedBody {
    tokens_with_literals: Vec<String>,
    tokens_without_literals: Vec<String>,
    literals: Vec<String>,
    const_types_by_idx: BTreeMap<usize, &'static str>,
    fixed_int_types_by_idx: BTreeMap<usize, FixedIntLit>,
}

/// Source position of a token, used to attach scope-resolved tags to identifier tokens.
type SpanKey = (usize, usize);

fn span_key(span: Span) -> SpanKey {
    let lc = span.start();
    (lc.line, lc.column)
}

fn is_binding_name(name: &str) -> bool {
    // PascalCase names in patterns are unit variants / constants, never fresh bindings.
    !name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

/// Collects the binding identifiers of a pattern in source order.
///
/// The flag marks shorthand struct patterns (`Foo { x }`) whose binding name is tied to
/// the field name and therefore cannot be alpha-renamed independently.
struct PatBinders<'e> {
    env: &'e PatternEnv,
    /// Whether the pattern is refutable (`match` arm, `if let`, `while let`, `let`-`else`),
    /// where a bare identifier may name a constant brought in by a glob import.
    refutable: bool,
    binders: Vec<(Ident, bool)>,
}

impl PatBinders<'_> {
    /// Whether a bare (no `ref`/`mut`/`@`) identifier pattern introduces a fresh binding
    /// rather than matching against a visible constant.
    fn bare_ident_binds(&self, name: &str) -> bool {
        is_binding_name(name)
            && !self.env.constants.contains(name)
            && !(self.refutable && self.env.has_glob)
    }
}

impl<'ast> Visit<'ast> for PatBinders<'_> {
    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        let bare = node.by_ref.is_none() && node.mutability.is_none() && node.subpat.is_none();
        let name = node.ident.to_string();
        let binds = if bare {
            self.bare_ident_binds(&name)
        } else {
            is_binding_name(&name)
        };
        if binds {
            self.binders.push((node.ident.clone(), false));
        }
        syn::visit::visit_pat_ident(self, node);
    }

    fn visit_field_pat(&mut self, node: &'ast syn::FieldPat) {
        if node.colon_token.is_none()
            && let syn::Pat::Ident(pat_ident) = node.pat.as_ref()
        {
            let bare = pat_ident.by_ref.is_none()
                && pat_ident.mutability.is_none()
                && pat_ident.subpat.is_none();
            if !bare || self.bare_ident_binds(&pat_ident.ident.to_string()) {
                self.binders.push((pat_ident.ident.clone(), true));
            }
            if let Some((_, subpat)) = &pat_ident.subpat {
                self.visit_pat(subpat);
            }
            return;
        }
        syn::visit::visit_field_pat(self, node);
    }
}

struct Binding {
    name: String,
    tag: String,
}

/// Lexical scope resolver mapping every bound identifier occurrence (by span) to its
/// normalized tag.
#[derive(Default)]
struct ScopeResolver {
    env: PatternEnv,
    scopes: Vec<Vec<Binding>>,
    next_local: usize,
    resolved: BTreeMap<SpanKey, String>,
    /// Inline format captures (`"{NAME}"`, `"{:NAME$}"`, `"{:.NAME$}"`) that do not resolve
    /// to a local binding or named format argument.
    unbound_captures: BTreeSet<String>,
    /// Spans of non-value identifier labels (such as named format argument labels `name = expr`)
    /// that must neither be renamed nor treated as free item references.
    non_free_spans: BTreeSet<SpanKey>,
    /// First macro body that failed AST parsing (blocks auto-extraction rather than falling back
    /// to flat token renaming).
    unparseable_macro: Option<String>,
}

impl ScopeResolver {
    fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn lookup(&self, name: &str) -> Option<&str> {
        self.scopes
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().rev())
            .find(|b| b.name == name)
            .map(|b| b.tag.as_str())
    }

    fn display(ident: &Ident, tag: &str, shorthand_field: bool) -> String {
        if shorthand_field {
            format!("FIELD:{ident}={tag}")
        } else {
            tag.to_owned()
        }
    }

    fn bind(&mut self, ident: &Ident, tag: String, shorthand_field: bool) {
        self.resolved.insert(
            span_key(ident.span()),
            Self::display(ident, &tag, shorthand_field),
        );
        if self.scopes.is_empty() {
            self.push_scope();
        }
        if let Some(frame) = self.scopes.last_mut() {
            frame.push(Binding {
                name: ident.to_string(),
                tag,
            });
        }
    }

    fn bind_pat(&mut self, pat: &syn::Pat, refutable: bool) {
        let mut collector = PatBinders {
            env: &self.env,
            refutable,
            binders: Vec::new(),
        };
        collector.visit_pat(pat);
        let mut pat_tags: BTreeMap<String, String> = BTreeMap::new();
        for (ident, shorthand) in collector.binders {
            let tag = pat_tags
                .entry(ident.to_string())
                .or_insert_with(|| {
                    let tag = format!("$local{}", self.next_local);
                    self.next_local += 1;
                    tag
                })
                .clone();
            self.bind(&ident, tag, shorthand);
        }
    }

    fn resolve_use(&mut self, ident: &Ident, shorthand_field: bool) {
        let name = ident.to_string();
        if let Some(tag) = self.lookup(&name) {
            let display = Self::display(ident, tag, shorthand_field);
            self.resolved.insert(span_key(ident.span()), display);
        }
    }

    /// Visit an AST-parsed allowed macro body so struct shorthands, `vec![elem; len]`,
    /// `matches!` pattern bindings/guards, and format-string captures are resolved accurately.
    fn visit_parsed_macro(&mut self, body: &ParsedMacroBody) {
        match body {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for expr in exprs {
                    self.visit_expr(expr);
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.push_scope();
                self.bind_pat(pat, true);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
                self.pop_scope();
            }
            ParsedMacroBody::FormatCall {
                fmt_arg_index,
                args,
            } => {
                let mut named_args = BTreeSet::new();
                for arg in args {
                    if let FormatMacroArg::Named { name, .. } = arg {
                        named_args.insert(name.to_string());
                        self.non_free_spans.insert(span_key(name.span()));
                    }
                }
                if let Some(FormatMacroArg::Positional(syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(lit_str),
                    attrs,
                }))) = args.get(*fmt_arg_index)
                    && attrs.is_empty()
                {
                    self.resolve_format_captures(lit_str, &named_args);
                }
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(expr)
                        | FormatMacroArg::Named { value: expr, .. } => {
                            self.visit_expr(expr);
                        }
                    }
                }
            }
        }
    }

    /// Attach resolved tags of inline format captures (`"{name}"`, `"{:w$}"`, `"{:.p$}"`)
    /// to the format string literal token so captures of differently-bound locals never
    /// compare equal, and record unbound captures for cross-file resolution checks.
    fn resolve_format_captures(&mut self, lit: &syn::LitStr, named_args: &BTreeSet<String>) {
        let text = lit.value();
        let mut tags = Vec::new();
        for name in inline_format_captures(&text) {
            if named_args.contains(&name) {
                continue;
            }
            match self.lookup(&name) {
                Some(tag) => tags.push(tag.to_owned()),
                None => {
                    tags.push(format!("FREE:{name}"));
                    self.unbound_captures.insert(name);
                }
            }
        }
        if !tags.is_empty() {
            self.resolved
                .insert(span_key(lit.span()), format!("FMTCAP:{}", tags.join(",")));
        }
    }
}

fn is_fmt_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

fn is_fmt_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn read_fmt_ident(chars: &[char], start: usize) -> Option<(String, usize)> {
    if !chars.get(start).is_some_and(|c| is_fmt_ident_start(*c)) {
        return None;
    }
    let mut end = start + 1;
    while chars.get(end).is_some_and(|c| is_fmt_ident_continue(*c)) {
        end += 1;
    }
    let ident: String = chars[start..end].iter().collect();
    if ident == "_" {
        return None;
    }
    Some((ident, end))
}

fn is_fmt_align(c: char) -> bool {
    matches!(c, '<' | '^' | '>')
}

/// Names captured inline by a decoded format string (`{name}`, `{name:?}`, `{:w$}`,
/// `{:.p$}`, `{x:0>w$.p$}`, etc.).
pub(super) fn inline_format_captures(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut names = Vec::new();
    let mut i = 0usize;
    while i < chars.len() {
        if chars[i] == '}' {
            i += if chars.get(i + 1) == Some(&'}') { 2 } else { 1 };
            continue;
        }
        if chars[i] != '{' {
            i += 1;
            continue;
        }
        if chars.get(i + 1) == Some(&'{') {
            i += 2;
            continue;
        }
        let mut p = i + 1;
        if let Some((arg, next)) = read_fmt_ident(&chars, p) {
            if matches!(chars.get(next), Some('}' | ':')) {
                names.push(arg);
            }
            p = next;
        } else {
            while chars.get(p).is_some_and(char::is_ascii_digit) {
                p += 1;
            }
        }
        if chars.get(p) == Some(&'}') {
            i = p + 1;
            continue;
        }
        if chars.get(p) != Some(&':') {
            i = p.max(i + 1);
            continue;
        }
        // Format spec after `:`: [[fill]align][sign]['#']['0'][width]['.' precision]type
        p += 1;
        if chars.get(p + 1).is_some_and(|c| is_fmt_align(*c)) {
            p += 2;
        } else if chars.get(p).is_some_and(|c| is_fmt_align(*c)) {
            p += 1;
        }
        if matches!(chars.get(p), Some('+' | '-')) {
            p += 1;
        }
        if chars.get(p) == Some(&'#') {
            p += 1;
        }
        if chars.get(p) == Some(&'0') {
            p += 1;
        }
        // Optional dynamic width `<ident>$` or numeric width `<digits>[$]`.
        if let Some((w_ident, next)) = read_fmt_ident(&chars, p)
            && chars.get(next) == Some(&'$')
        {
            names.push(w_ident);
            p = next + 1;
        } else {
            while chars.get(p).is_some_and(char::is_ascii_digit) {
                p += 1;
            }
            if chars.get(p) == Some(&'$') {
                p += 1;
            }
        }
        // Optional precision: `.` followed by `*`, `<ident>$`, or `<digits>[$]`.
        if chars.get(p) == Some(&'.') {
            p += 1;
            if chars.get(p) == Some(&'*') {
                p += 1;
            } else if let Some((pr_ident, next)) = read_fmt_ident(&chars, p)
                && chars.get(next) == Some(&'$')
            {
                names.push(pr_ident);
                p = next + 1;
            } else {
                while chars.get(p).is_some_and(char::is_ascii_digit) {
                    p += 1;
                }
                if chars.get(p) == Some(&'$') {
                    p += 1;
                }
            }
        }
        while p < chars.len() && chars[p] != '}' {
            p += 1;
        }
        i = if chars.get(p) == Some(&'}') {
            p + 1
        } else {
            p.max(i + 1)
        };
    }
    names
}

impl<'ast> Visit<'ast> for ScopeResolver {
    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.push_scope();
        syn::visit::visit_block(self, node);
        self.pop_scope();
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        let let_else = node.init.as_ref().is_some_and(|i| i.diverge.is_some());
        self.bind_pat(&node.pat, let_else);
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {
        // Nested items cannot capture locals; their identifiers stay literal.
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.push_scope();
        for input in &node.inputs {
            self.bind_pat(input, false);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.push_scope();
        self.bind_pat(&node.pat, false);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        self.push_scope();
        self.bind_pat(&node.pat, true);
        if let Some((_, guard)) = &node.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        // `if let` / let-chain bindings are visible in the `then` branch only.
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.then_branch);
        self.pop_scope();
        if let Some((_, else_branch)) = &node.else_branch {
            self.visit_expr(else_branch);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        self.visit_expr(&node.expr);
        self.bind_pat(&node.pat, true);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if node.qself.is_none()
            && node.path.leading_colon.is_none()
            && node.path.segments.len() == 1
            && node.path.segments[0].arguments.is_none()
        {
            self.resolve_use(&node.path.segments[0].ident, false);
            return;
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_field_value(&mut self, node: &'ast syn::FieldValue) {
        // Shorthand `Foo { x }` ties the local name to the field name.
        if node.colon_token.is_none()
            && let syn::Member::Named(ident) = &node.member
        {
            self.resolve_use(ident, true);
            return;
        }
        syn::visit::visit_field_value(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        match parse_known_macro(node) {
            Some(Ok(body)) => self.visit_parsed_macro(&body),
            Some(Err(e)) => {
                self.unparseable_macro.get_or_insert(e);
            }
            None => {
                let path_str = node
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                self.unparseable_macro.get_or_insert_with(|| {
                    format!("body uses macro `{path_str}!`, whose syntax cannot be parsed as AST")
                });
            }
        }
    }
}

/// Neighbouring-token context of an identifier inside a flat token-tree sequence.
struct IdentContext {
    prev_is_dot: bool,
    prev_is_path: bool,
    next_is_path: bool,
    next_is_bang: bool,
    next_is_single_colon: bool,
}

impl IdentContext {
    fn at(trees: &[TokenTree], idx: usize) -> Self {
        let punct_at = |offset: isize, ch: char| {
            idx.checked_add_signed(offset)
                .and_then(|i| trees.get(i))
                .is_some_and(|tt| matches!(tt, TokenTree::Punct(p) if p.as_char() == ch))
        };
        let next_is_path = punct_at(1, ':') && punct_at(2, ':');
        Self {
            prev_is_dot: punct_at(-1, '.'),
            prev_is_path: punct_at(-2, ':') && punct_at(-1, ':'),
            next_is_path,
            next_is_bang: punct_at(1, '!'),
            next_is_single_colon: punct_at(1, ':') && !next_is_path,
        }
    }
}

/// Token-walking normalizer state: emits resolved tags for bound identifiers and keeps
/// literal names for free identifiers.
struct StrictNormContext<'a> {
    self_fn_name: String,
    resolved: &'a BTreeMap<SpanKey, String>,
    inlined_const_types: &'a BTreeMap<SpanKey, &'static str>,
    fixed_int_spans: &'a BTreeMap<SpanKey, FixedIntLit>,
    out: StrictNormalizedBody,
}

impl StrictNormContext<'_> {
    fn push(&mut self, token: String) {
        self.out.tokens_without_literals.push(token.clone());
        self.out.tokens_with_literals.push(token);
    }

    fn walk(&mut self, stream: TokenStream) {
        let trees: Vec<TokenTree> = stream.into_iter().collect();
        for (idx, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Group(g) => {
                    let (open, close) = match g.delimiter() {
                        Delimiter::Parenthesis => ("(", ")"),
                        Delimiter::Brace => ("{", "}"),
                        Delimiter::Bracket => ("[", "]"),
                        Delimiter::None => ("", ""),
                    };
                    if !open.is_empty() {
                        self.push(open.to_owned());
                    }
                    self.walk(g.stream());
                    if !close.is_empty() {
                        self.push(close.to_owned());
                    }
                }
                TokenTree::Punct(p) => self.push(p.as_char().to_string()),
                TokenTree::Literal(lit) => {
                    let s = lit.to_string();
                    let tok_idx = self.out.tokens_with_literals.len();
                    let key = span_key(lit.span());
                    if let Some(&ty) = self.inlined_const_types.get(&key) {
                        self.out.const_types_by_idx.insert(tok_idx, ty);
                    } else if let Some(&fixed) = self.fixed_int_spans.get(&key) {
                        self.out.fixed_int_types_by_idx.insert(tok_idx, fixed);
                    }
                    self.out.tokens_with_literals.push(format!("LIT:{s}"));
                    self.out.tokens_without_literals.push("$LIT".to_owned());
                    self.out.literals.push(s);
                    if let Some(captures) = self.resolved.get(&key) {
                        self.push(captures.clone());
                    }
                }
                TokenTree::Ident(id) => {
                    let token = self.normalize_ident(id, &IdentContext::at(&trees, idx));
                    let tok_idx = self.out.tokens_with_literals.len();
                    if matches!(token.as_str(), "ID:true" | "ID:false")
                        && let Some(&ty) = self.inlined_const_types.get(&span_key(id.span()))
                    {
                        self.out.const_types_by_idx.insert(tok_idx, ty);
                    }
                    self.push(token);
                }
            }
        }
    }

    fn normalize_ident(&self, id: &Ident, ctx: &IdentContext) -> String {
        if let Some(tag) = self.resolved.get(&span_key(id.span())) {
            return tag.clone();
        }
        let s = id.to_string();
        if !ctx.prev_is_dot && !ctx.prev_is_path && !ctx.next_is_bang && s == self.self_fn_name {
            "$SELF_FN".to_owned()
        } else {
            format!("ID:{s}")
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KnownIntBinding {
    Val(&'static str),
    Ref(&'static str),
}

fn parse_prim_int_type(ty: &syn::Type) -> Option<&'static str> {
    match ty {
        syn::Type::Paren(p) => parse_prim_int_type(&p.elem),
        syn::Type::Group(g) => parse_prim_int_type(&g.elem),
        syn::Type::Path(tp)
            if tp.qself.is_none()
                && tp.path.leading_colon.is_none()
                && tp.path.segments.len() == 1
                && matches!(tp.path.segments[0].arguments, syn::PathArguments::None) =>
        {
            static_int_type_name(&tp.path.segments[0].ident.to_string())
        }
        _ => None,
    }
}

fn parse_int_binding(ty: &syn::Type) -> Option<KnownIntBinding> {
    match ty {
        syn::Type::Paren(p) => parse_int_binding(&p.elem),
        syn::Type::Group(g) => parse_int_binding(&g.elem),
        syn::Type::Reference(r) => parse_prim_int_type(&r.elem).map(KnownIntBinding::Ref),
        other => parse_prim_int_type(other).map(KnownIntBinding::Val),
    }
}

/// Collect unsuffixed integer literal spans whose integer type is strictly fixed by
/// immediate syntactic context (comparison against `.len()`, comparison against a typed
/// integer binding/literal/cast, explicitly typed `let x: T = lit`, or direct primitive
/// integer `return`/tail). Never infers through casts (`as`), shifts (`<<`/`>>`), unary `!`,
/// `&lit`, or untyped `let`.
fn collect_type_fixed_int_spans(
    func: &syn::ItemFn,
    inlined_const_types: &BTreeMap<SpanKey, &'static str>,
) -> BTreeMap<SpanKey, FixedIntLit> {
    struct FixedIntCollector<'a> {
        inlined_const_types: &'a BTreeMap<SpanKey, &'static str>,
        scopes: Vec<BTreeMap<String, Option<KnownIntBinding>>>,
        return_int_ty: Option<&'static str>,
        nested_fn_depth: usize,
        out: BTreeMap<SpanKey, FixedIntLit>,
        conflicts: BTreeSet<SpanKey>,
    }

    impl FixedIntCollector<'_> {
        fn push_scope(&mut self) {
            self.scopes.push(BTreeMap::new());
        }

        fn pop_scope(&mut self) {
            self.scopes.pop();
        }

        fn lookup(&self, name: &str) -> Option<KnownIntBinding> {
            for frame in self.scopes.iter().rev() {
                if let Some(entry) = frame.get(name) {
                    return *entry;
                }
            }
            None
        }

        fn bind_name(&mut self, name: String, binding: Option<KnownIntBinding>) {
            if let Some(frame) = self.scopes.last_mut() {
                frame.insert(name, binding);
            }
        }

        fn shadow_pat(&mut self, pat: &syn::Pat) {
            let mut names = Vec::new();
            pat_idents(pat, &mut names);
            for name in names {
                self.bind_name(name, None);
            }
        }

        fn record_span(&mut self, span: Span, fixed: FixedIntLit) {
            let key = span_key(span);
            if self.conflicts.contains(&key) {
                return;
            }
            match self.out.get(&key) {
                Some(&prev) if prev != fixed => {
                    self.out.remove(&key);
                    self.conflicts.insert(key);
                }
                Some(_) => {}
                None => {
                    self.out.insert(key, fixed);
                }
            }
        }

        fn record_fixed_int_expr(&mut self, expr: &syn::Expr, ty: &'static str) {
            match expr {
                syn::Expr::Paren(p) if p.attrs.is_empty() => {
                    self.record_fixed_int_expr(&p.expr, ty);
                }
                syn::Expr::Group(g) if g.attrs.is_empty() => {
                    self.record_fixed_int_expr(&g.expr, ty);
                }
                syn::Expr::Lit(el) if el.attrs.is_empty() => {
                    if let syn::Lit::Int(li) = &el.lit
                        && li.suffix().is_empty()
                    {
                        self.record_span(li.span(), FixedIntLit { ty, negated: false });
                    }
                }
                syn::Expr::Unary(u)
                    if u.attrs.is_empty()
                        && matches!(u.op, syn::UnOp::Neg(_))
                        && is_signed_int_type(ty) =>
                {
                    let inner = strip_parens_expr(&u.expr);
                    if let syn::Expr::Lit(el) = inner
                        && el.attrs.is_empty()
                        && let syn::Lit::Int(li) = &el.lit
                        && li.suffix().is_empty()
                    {
                        self.record_span(li.span(), FixedIntLit { ty, negated: true });
                    }
                }
                _ => {}
            }
        }

        fn known_int_expr_type(&self, expr: &syn::Expr) -> Option<&'static str> {
            match expr {
                syn::Expr::Paren(p) if p.attrs.is_empty() => self.known_int_expr_type(&p.expr),
                syn::Expr::Group(g) if g.attrs.is_empty() => self.known_int_expr_type(&g.expr),
                syn::Expr::MethodCall(mc)
                    if mc.attrs.is_empty()
                        && mc.turbofish.is_none()
                        && mc.args.is_empty()
                        && mc.method == "len" =>
                {
                    Some("usize")
                }
                syn::Expr::Cast(c) if c.attrs.is_empty() => parse_prim_int_type(&c.ty),
                syn::Expr::Lit(el) if el.attrs.is_empty() => {
                    let syn::Lit::Int(li) = &el.lit else {
                        return None;
                    };
                    if let Some(&cty) = self.inlined_const_types.get(&span_key(li.span())) {
                        return static_int_type_name(cty);
                    }
                    static_int_type_name(li.suffix())
                }
                syn::Expr::Path(ep)
                    if ep.attrs.is_empty()
                        && ep.qself.is_none()
                        && ep.path.leading_colon.is_none()
                        && ep.path.segments.len() == 1
                        && matches!(ep.path.segments[0].arguments, syn::PathArguments::None) =>
                {
                    match self.lookup(&ep.path.segments[0].ident.to_string()) {
                        Some(KnownIntBinding::Val(ty)) => Some(ty),
                        _ => None,
                    }
                }
                syn::Expr::Unary(u)
                    if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Deref(_)) =>
                {
                    if let syn::Expr::Path(ep) = u.expr.as_ref()
                        && ep.attrs.is_empty()
                        && ep.qself.is_none()
                        && ep.path.leading_colon.is_none()
                        && ep.path.segments.len() == 1
                        && matches!(ep.path.segments[0].arguments, syn::PathArguments::None)
                    {
                        match self.lookup(&ep.path.segments[0].ident.to_string()) {
                            Some(KnownIntBinding::Ref(ty)) => Some(ty),
                            _ => None,
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
    }

    impl<'ast> Visit<'ast> for FixedIntCollector<'_> {
        fn visit_item(&mut self, _: &'ast syn::Item) {
            // Nested items have independent scopes and return types.
        }

        fn visit_block(&mut self, node: &'ast syn::Block) {
            self.push_scope();
            syn::visit::visit_block(self, node);
            self.pop_scope();
        }

        fn visit_local(&mut self, node: &'ast syn::Local) {
            if let Some(init) = &node.init {
                self.visit_expr(&init.expr);
                if let Some((_, diverge)) = &init.diverge {
                    self.visit_expr(diverge);
                }
            }
            if let syn::Pat::Type(pt) = &node.pat {
                if let Some(ty) = parse_prim_int_type(&pt.ty)
                    && let Some(init) = &node.init
                {
                    self.record_fixed_int_expr(&init.expr, ty);
                }
                if let syn::Pat::Ident(pi) = pt.pat.as_ref()
                    && pi.by_ref.is_none()
                    && pi.subpat.is_none()
                {
                    self.bind_name(pi.ident.to_string(), parse_int_binding(&pt.ty));
                } else {
                    self.shadow_pat(&node.pat);
                }
            } else {
                self.shadow_pat(&node.pat);
            }
        }

        fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
            if matches!(
                node.op,
                syn::BinOp::Eq(_)
                    | syn::BinOp::Ne(_)
                    | syn::BinOp::Lt(_)
                    | syn::BinOp::Le(_)
                    | syn::BinOp::Gt(_)
                    | syn::BinOp::Ge(_)
            ) {
                if let Some(lty) = self.known_int_expr_type(&node.left) {
                    self.record_fixed_int_expr(&node.right, lty);
                }
                if let Some(rty) = self.known_int_expr_type(&node.right) {
                    self.record_fixed_int_expr(&node.left, rty);
                }
            }
            syn::visit::visit_expr_binary(self, node);
        }

        fn visit_expr_return(&mut self, node: &'ast syn::ExprReturn) {
            if self.nested_fn_depth == 0
                && let Some(ret_ty) = self.return_int_ty
                && let Some(expr) = &node.expr
            {
                self.record_fixed_int_expr(expr, ret_ty);
            }
            syn::visit::visit_expr_return(self, node);
        }

        fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
            self.push_scope();
            for input in &node.inputs {
                if let syn::Pat::Type(pt) = input
                    && let syn::Pat::Ident(pi) = pt.pat.as_ref()
                    && pi.by_ref.is_none()
                    && pi.subpat.is_none()
                {
                    self.bind_name(pi.ident.to_string(), parse_int_binding(&pt.ty));
                } else {
                    self.shadow_pat(input);
                }
            }
            self.nested_fn_depth += 1;
            self.visit_expr(&node.body);
            self.nested_fn_depth -= 1;
            self.pop_scope();
        }

        fn visit_expr_async(&mut self, node: &'ast syn::ExprAsync) {
            self.nested_fn_depth += 1;
            self.visit_block(&node.block);
            self.nested_fn_depth -= 1;
        }

        fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
            self.visit_expr(&node.expr);
            self.push_scope();
            self.shadow_pat(&node.pat);
            self.visit_block(&node.body);
            self.pop_scope();
        }

        fn visit_arm(&mut self, node: &'ast syn::Arm) {
            self.push_scope();
            self.shadow_pat(&node.pat);
            if let Some((_, guard)) = &node.guard {
                self.visit_expr(guard);
            }
            self.visit_expr(&node.body);
            self.pop_scope();
        }

        fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
            self.push_scope();
            self.visit_expr(&node.cond);
            self.visit_block(&node.then_branch);
            self.pop_scope();
            if let Some((_, else_branch)) = &node.else_branch {
                self.visit_expr(else_branch);
            }
        }

        fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
            self.push_scope();
            self.visit_expr(&node.cond);
            self.visit_block(&node.body);
            self.pop_scope();
        }

        fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
            self.visit_expr(&node.expr);
            self.shadow_pat(&node.pat);
        }
    }

    let return_int_ty = match &func.sig.output {
        syn::ReturnType::Type(_, ty) => parse_prim_int_type(ty),
        syn::ReturnType::Default => None,
    };
    let mut collector = FixedIntCollector {
        inlined_const_types,
        scopes: Vec::new(),
        return_int_ty,
        nested_fn_depth: 0,
        out: BTreeMap::new(),
        conflicts: BTreeSet::new(),
    };
    collector.push_scope();
    for input in &func.sig.inputs {
        if let syn::FnArg::Typed(pt) = input {
            if let syn::Pat::Ident(pi) = pt.pat.as_ref()
                && pi.by_ref.is_none()
                && pi.subpat.is_none()
            {
                collector.bind_name(pi.ident.to_string(), parse_int_binding(&pt.ty));
            } else {
                collector.shadow_pat(&pt.pat);
            }
        }
    }
    if let Some(ret_ty) = return_int_ty
        && let Some(syn::Stmt::Expr(tail, None)) = func.block.stmts.last()
    {
        collector.record_fixed_int_expr(tail, ret_ty);
    }
    collector.visit_block(&func.block);
    collector.pop_scope();
    collector.out
}

/// Resolve every bound identifier of `func` (parameters and locals), optionally mapping
/// parameters at `extra_param_indices` to `$EXTRA{k}` placeholders instead of `$arg{N}`.
fn resolve_bindings_with_extras(
    func: &syn::ItemFn,
    env: &PatternEnv,
    extra_param_indices: &[usize],
) -> ScopeResolver {
    let mut resolver = ScopeResolver {
        env: env.clone(),
        ..ScopeResolver::default()
    };
    resolver.push_scope();
    let mut arg_idx = 0usize;
    let mut param_idx = 0usize;
    for input in &func.sig.inputs {
        if let syn::FnArg::Typed(pat_ty) = input
            && let syn::Pat::Ident(pat_ident) = pat_ty.pat.as_ref()
        {
            if let Some(extra_pos) = extra_param_indices.iter().position(|&i| i == param_idx) {
                resolver.bind(&pat_ident.ident, format!("$EXTRA{extra_pos}"), false);
            } else {
                resolver.bind(&pat_ident.ident, format!("$arg{arg_idx}"), false);
                arg_idx += 1;
            }
            param_idx += 1;
        }
    }
    resolver.visit_block(&func.block);
    resolver
}

/// Resolve every bound identifier of `func` (parameters and locals).
fn resolve_bindings(func: &syn::ItemFn, env: &PatternEnv) -> ScopeResolver {
    resolve_bindings_with_extras(func, env, &[])
}

fn pattern_const_scope(env: &PatternEnv) -> ConstScope {
    let call_span = Span::call_site();
    let frame = env
        .constants
        .iter()
        .filter_map(|name| {
            syn::parse_str::<Ident>(name)
                .ok()
                .map(|_| (name.clone(), Ident::new(name, call_span)))
        })
        .collect();
    ConstScope::new(frame)
}

/// Result of normalizing a function body with semantic canonicalization and
/// optional designated extra parameters mapped to `$EXTRA{k}` placeholders.
pub(super) struct SemanticBodyTokens {
    pub(super) tokens: Vec<String>,
    /// Declared primitive types of literals produced by inlining local `const` items,
    /// keyed by token index in `tokens`.
    pub(super) const_types_by_idx: BTreeMap<usize, &'static str>,
    /// Types of unsuffixed integer literals proven fixed by immediate AST context,
    /// keyed by token index in `tokens`.
    pub(super) fixed_int_types_by_idx: BTreeMap<usize, FixedIntLit>,
    /// Names of local primitive `const` items completely inlined with zero remaining
    /// free references in the post-canonicalization function.
    pub(super) inlined_const_names: BTreeSet<String>,
}

/// Safety-check and semantically canonicalize `func`'s body (hex predicates + local
/// primitive `const` inlining), mapping `extra_param_indices` to `$EXTRA{k}` placeholders.
pub(super) fn normalize_body_semantic(
    func: &syn::ItemFn,
    env: &PatternEnv,
    consts: &PrimitiveConstMap,
    extra_param_indices: &[usize],
) -> Result<SemanticBodyTokens, String> {
    let pat_env = body_pattern_env(func, env)?;
    let mut canon_fn = func.clone();
    let const_scope = PrimitiveConstScope::new(consts.clone());
    let pat_consts = pattern_const_scope(&pat_env);
    let record = canonicalize_fn_block(
        &canon_fn.sig,
        &mut canon_fn.block,
        &const_scope,
        &pat_consts,
    );
    let resolver = resolve_bindings_with_extras(&canon_fn, &pat_env, extra_param_indices);
    if let Some(err) = resolver.unparseable_macro {
        return Err(err);
    }
    let fixed_int_spans = collect_type_fixed_int_spans(&canon_fn, &record.inlined_const_types);
    let post_canon_free = free_identifiers(&canon_fn, &pat_env);
    let fully_inlined_consts: BTreeSet<String> = record
        .inlined_const_names
        .into_iter()
        .filter(|name| !post_canon_free.contains(name))
        .collect();
    let mut ctx = StrictNormContext {
        self_fn_name: canon_fn.sig.ident.to_string(),
        resolved: &resolver.resolved,
        inlined_const_types: &record.inlined_const_types,
        fixed_int_spans: &fixed_int_spans,
        out: StrictNormalizedBody::default(),
    };
    ctx.walk(canon_fn.block.to_token_stream());
    Ok(SemanticBodyTokens {
        tokens: ctx.out.tokens_with_literals,
        const_types_by_idx: ctx.out.const_types_by_idx,
        fixed_int_types_by_idx: ctx.out.fixed_int_types_by_idx,
        inlined_const_names: fully_inlined_consts,
    })
}

fn strict_normalize_body_semantic(
    func: &syn::ItemFn,
    env: &PatternEnv,
    consts: &PrimitiveConstMap,
) -> Result<StrictNormalizedBody, String> {
    let mut canon_fn = func.clone();
    let const_scope = PrimitiveConstScope::new(consts.clone());
    let pat_consts = pattern_const_scope(env);
    let record = canonicalize_fn_block(
        &canon_fn.sig,
        &mut canon_fn.block,
        &const_scope,
        &pat_consts,
    );
    let resolver = resolve_bindings(&canon_fn, env);
    if let Some(err) = resolver.unparseable_macro {
        return Err(err);
    }
    let fixed_int_spans = collect_type_fixed_int_spans(&canon_fn, &record.inlined_const_types);
    let mut ctx = StrictNormContext {
        self_fn_name: canon_fn.sig.ident.to_string(),
        resolved: &resolver.resolved,
        inlined_const_types: &record.inlined_const_types,
        fixed_int_spans: &fixed_int_spans,
        out: StrictNormalizedBody::default(),
    };
    ctx.walk(canon_fn.block.to_token_stream());
    Ok(ctx.out)
}

/// Free (unbound) names `func` refers to in its signature types and body: path heads,
/// types, constants, free functions, and inline format captures. Bound parameters and
/// locals, generic parameters, fields, methods, macro names, keywords, and the
/// function's own name are excluded.
pub(super) fn free_identifiers(func: &syn::ItemFn, env: &PatternEnv) -> BTreeSet<String> {
    let resolver = resolve_bindings(func, env);
    let mut excluded: BTreeSet<String> = func
        .sig
        .generics
        .params
        .iter()
        .map(|p| match p {
            syn::GenericParam::Type(t) => t.ident.to_string(),
            syn::GenericParam::Const(c) => c.ident.to_string(),
            syn::GenericParam::Lifetime(l) => l.lifetime.ident.to_string(),
        })
        .collect();
    excluded.insert(func.sig.ident.to_string());

    let mut out = resolver.unbound_captures.clone();
    let mut collect = |stream: TokenStream, skip_before_colon: bool| {
        collect_free_idents(
            stream,
            &resolver.resolved,
            &resolver.non_free_spans,
            &excluded,
            skip_before_colon,
            &mut out,
        );
    };
    // In signature / generic / `where`-clause type streams, an identifier before a single
    // `:` (e.g. `where Tag: Check<T>`) is a type head, never a struct field name.
    collect(func.sig.generics.to_token_stream(), false);
    collect(func.sig.generics.where_clause.to_token_stream(), false);
    for input in &func.sig.inputs {
        if let syn::FnArg::Typed(pat_ty) = input {
            collect(pat_ty.ty.to_token_stream(), false);
        }
    }
    collect(func.sig.output.to_token_stream(), false);
    collect(func.block.to_token_stream(), true);
    out.retain(|name| !excluded.contains(name));
    out
}

fn collect_free_idents(
    stream: TokenStream,
    resolved: &BTreeMap<SpanKey, String>,
    non_free_spans: &BTreeSet<SpanKey>,
    excluded: &BTreeSet<String>,
    skip_before_colon: bool,
    out: &mut BTreeSet<String>,
) {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    for (idx, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(g) => collect_free_idents(
                g.stream(),
                resolved,
                non_free_spans,
                excluded,
                skip_before_colon,
                out,
            ),
            TokenTree::Ident(id) => {
                let ctx = IdentContext::at(&trees, idx);
                let lifetime = idx
                    .checked_sub(1)
                    .and_then(|i| trees.get(i))
                    .is_some_and(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == '\''));
                let name = id.to_string();
                let key = span_key(id.span());
                if resolved.contains_key(&key)
                    || non_free_spans.contains(&key)
                    || lifetime
                    || ctx.prev_is_dot
                    || ctx.prev_is_path
                    || ctx.next_is_bang
                    || (skip_before_colon && ctx.next_is_single_colon)
                    || is_keyword(&name)
                    || excluded.contains(&name)
                {
                    continue;
                }
                out.insert(name);
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

fn is_primitive_type_ident(name: &str) -> bool {
    matches!(
        name,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
            | "bool"
            | "char"
            | "str"
    )
}

fn is_allowlisted_std_assoc(owner: &str, name: &str) -> bool {
    matches!(
        (owner, name),
        ("BTreeMap" | "BTreeSet" | "Box" | "String" | "Vec", "new")
            | ("String" | "Vec", "with_capacity")
            | ("String", "from")
            | ("Option", "Some" | "None")
            | ("Result", "Ok" | "Err")
    )
}

/// Whether `func` may call a trait method or reference a trait associated item that needs
/// a trait import in scope: `.m(..)`, `.m::<..>(..)`, `Type::item` (including turbofish
/// and associated constants), or `write!`/`writeln!`.
pub(super) fn uses_method_calls(func: &syn::ItemFn) -> bool {
    fn scan(stream: TokenStream) -> bool {
        let trees: Vec<TokenTree> = stream.into_iter().collect();
        trees.iter().enumerate().any(|(idx, tree)| match tree {
            TokenTree::Group(g) => scan(g.stream()),
            TokenTree::Ident(id) => {
                let ctx = IdentContext::at(&trees, idx);
                let next_is_call = matches!(
                    trees.get(idx + 1),
                    Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis
                );
                let next_is_turbofish = ctx.next_is_path
                    && matches!(trees.get(idx + 3), Some(TokenTree::Punct(p)) if p.as_char() == '<');
                let prev_owner_is_type = ctx.prev_is_path
                    && match idx.checked_sub(3).and_then(|i| trees.get(i)) {
                        Some(TokenTree::Ident(o)) => {
                            let s = o.to_string();
                            s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                                || is_primitive_type_ident(&s)
                        }
                        Some(TokenTree::Punct(p)) if p.as_char() == '>' => true,
                        _ => false,
                    };
                let macro_write = ctx.next_is_bang && (id == "write" || id == "writeln");
                macro_write
                    || (ctx.prev_is_dot && (next_is_call || ctx.next_is_path))
                    || (ctx.prev_is_path
                        && (next_is_call || next_is_turbofish || prev_owner_is_type))
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => false,
        })
    }
    scan(func.block.to_token_stream())
}

/// Additional guaranteed std inherent methods (ASCII/char/Option predicates) that never
/// require a non-prelude trait import.
const EXTRA_SAFE_STD_METHODS: &[&str] = &[
    "is_ascii",
    "is_ascii_alphabetic",
    "is_ascii_alphanumeric",
    "is_ascii_digit",
    "is_ascii_hexdigit",
    "is_ascii_lowercase",
    "is_ascii_uppercase",
    "is_none_or",
    "is_some_and",
];

/// Whether every call or associated path in `func.block` is a guaranteed std
/// inherent/prelude method or allowlisted std constructor/variant (rejecting any
/// non-allowlisted `Type::item` path, turbofish `::<>` associated call, or associated
/// constant that could resolve through a trait import).
pub(super) fn all_called_methods_are_std_safe(func: &syn::ItemFn) -> bool {
    fn scan(stream: TokenStream) -> bool {
        let trees: Vec<TokenTree> = stream.into_iter().collect();
        for (idx, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Group(g) => {
                    if !scan(g.stream()) {
                        return false;
                    }
                }
                TokenTree::Ident(id) => {
                    let ctx = IdentContext::at(&trees, idx);
                    let name = id.to_string();
                    let next_is_call = matches!(
                        trees.get(idx + 1),
                        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis
                    );
                    let next_is_turbofish = ctx.next_is_path
                        && matches!(trees.get(idx + 3), Some(TokenTree::Punct(p)) if p.as_char() == '<');
                    if ctx.next_is_bang && (name == "write" || name == "writeln") {
                        return false;
                    }
                    if ctx.prev_is_dot && (next_is_call || ctx.next_is_path) {
                        if !crate::semantic::is_safe_inherent_or_prelude_method(&name)
                            && !EXTRA_SAFE_STD_METHODS.contains(&name.as_str())
                        {
                            return false;
                        }
                    } else if ctx.prev_is_path {
                        let owner = idx.checked_sub(3).and_then(|i| trees.get(i));
                        match owner {
                            Some(TokenTree::Ident(o)) => {
                                let o_str = o.to_string();
                                let owner_is_type =
                                    o_str.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                                        || is_primitive_type_ident(&o_str);
                                if owner_is_type {
                                    if next_is_turbofish || !is_allowlisted_std_assoc(&o_str, &name)
                                    {
                                        return false;
                                    }
                                } else if next_is_call || next_is_turbofish {
                                    return false;
                                }
                            }
                            Some(TokenTree::Punct(p)) if p.as_char() == '>' => {
                                return false;
                            }
                            _ => {
                                if next_is_call || next_is_turbofish {
                                    return false;
                                }
                            }
                        }
                    }
                }
                TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
        true
    }
    scan(func.block.to_token_stream())
}

/// Whether `func` makes a call whose resolution may depend on a non-prelude trait import:
/// it calls methods ([`uses_method_calls`]) and at least one call or macro falls outside
/// the guaranteed inherent/prelude set.
pub(super) fn uses_potentially_ambiguous_trait_calls(func: &syn::ItemFn) -> bool {
    uses_method_calls(func) && !all_called_methods_are_std_safe(func)
}

fn is_simple_ident_expr(expr: &syn::Expr) -> bool {
    matches!(
        strip_parens_expr(expr),
        syn::Expr::Path(ep)
            if ep.attrs.is_empty()
                && ep.qself.is_none()
                && ep.path.leading_colon.is_none()
                && ep.path.segments.len() == 1
                && ep.path.segments[0].arguments.is_none()
    )
}

fn is_simple_literal_expr(expr: &syn::Expr) -> bool {
    match strip_parens_expr(expr) {
        syn::Expr::Lit(el) => el.attrs.is_empty(),
        syn::Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Neg(_)) => {
            matches!(strip_parens_expr(&u.expr), syn::Expr::Lit(el) if el.attrs.is_empty())
        }
        _ => false,
    }
}

fn is_self_field_expr(expr: &syn::Expr) -> bool {
    match strip_parens_expr(expr) {
        syn::Expr::Field(f) if f.attrs.is_empty() => matches!(
            strip_parens_expr(&f.base),
            syn::Expr::Path(ep)
                if ep.attrs.is_empty() && ep.qself.is_none() && ep.path.is_ident("self")
        ),
        _ => false,
    }
}

fn is_thin_forwarding_arg(expr: &syn::Expr) -> bool {
    let inner = strip_parens_expr(expr);
    if is_simple_ident_expr(inner) || is_simple_literal_expr(inner) || is_self_field_expr(inner) {
        return true;
    }
    if let syn::Expr::Unary(u) = inner
        && u.attrs.is_empty()
        && matches!(u.op, syn::UnOp::Deref(_))
    {
        let target = strip_parens_expr(&u.expr);
        return is_simple_ident_expr(target) || is_self_field_expr(target);
    }
    if let syn::Expr::Reference(r) = inner
        && r.attrs.is_empty()
    {
        let target = strip_parens_expr(&r.expr);
        return is_simple_ident_expr(target)
            || is_simple_literal_expr(target)
            || is_self_field_expr(target);
    }
    false
}

/// Unwrap a single-statement block to its sole inner expression (stripping grouping parens,
/// `.await`, `return`, and single-expression `unsafe { ... }` wrappers).
fn unwrap_single_block_expr(block: &syn::Block) -> Option<&syn::Expr> {
    let [syn::Stmt::Expr(first, _)] = block.stmts.as_slice() else {
        return None;
    };
    let mut expr = first;
    loop {
        match expr {
            syn::Expr::Paren(p) if p.attrs.is_empty() => expr = p.expr.as_ref(),
            syn::Expr::Group(g) if g.attrs.is_empty() => expr = g.expr.as_ref(),
            syn::Expr::Await(a) if a.attrs.is_empty() => expr = a.base.as_ref(),
            syn::Expr::Return(r) if r.attrs.is_empty() => expr = r.expr.as_deref()?,
            syn::Expr::Unsafe(u) if u.attrs.is_empty() => {
                let [syn::Stmt::Expr(inner, _)] = u.block.stmts.as_slice() else {
                    return None;
                };
                expr = inner;
            }
            _ => return Some(expr),
        }
    }
}

/// If `func`'s entire body is a single thin delegation call — one tail expression (or
/// single `return` statement) invoking a direct path callee `callee(args...)` (optionally
/// wrapped in `unsafe { ... }`, `.await`, or grouping parens) where every argument is a
/// simple identifier, literal, `self.<field>`, or reference/deref thereof — return the
/// callee path.
pub(super) fn thin_delegation_callee(func: &syn::ItemFn) -> Option<&syn::Path> {
    let expr = unwrap_single_block_expr(&func.block)?;
    let syn::Expr::Call(call) = expr else {
        return None;
    };
    if !call.attrs.is_empty() {
        return None;
    }
    let syn::Expr::Path(ep) = strip_parens_expr(&call.func) else {
        return None;
    };
    if !ep.attrs.is_empty() || ep.qself.is_some() {
        return None;
    }
    if !call.args.iter().all(is_thin_forwarding_arg) {
        return None;
    }
    Some(&ep.path)
}

/// Whether `block`'s entire body is a single direct delegation call:
/// - `helper(args...)`, `self::helper(args...)`, `Self::helper(args...)`,
/// - UFCS `<Self as Trait>::helper(self, args...)`, or
/// - method delegation `self.helper(args...)`,
///
/// forwarding only simple identifiers, literals, `self.<field>`, or `&`/`&mut`/`*` thereof.
pub(super) fn is_thin_delegation_block(block: &syn::Block) -> bool {
    let Some(expr) = unwrap_single_block_expr(block) else {
        return false;
    };
    match expr {
        syn::Expr::Call(call) if call.attrs.is_empty() => {
            let syn::Expr::Path(ep) = strip_parens_expr(&call.func) else {
                return false;
            };
            ep.attrs.is_empty() && call.args.iter().all(is_thin_forwarding_arg)
        }
        syn::Expr::MethodCall(mc) if mc.attrs.is_empty() => {
            let is_bare_self = matches!(
                strip_parens_expr(&mc.receiver),
                syn::Expr::Path(ep)
                    if ep.attrs.is_empty() && ep.qself.is_none() && ep.path.is_ident("self")
            );
            is_bare_self && mc.args.iter().all(is_thin_forwarding_arg)
        }
        _ => false,
    }
}

/// Whether `func` is a thin delegation wrapper (single tail-expression or `return` direct
/// call forwarding only simple identifiers, literals, `self.<field>`, or references thereof).
pub(super) fn is_thin_delegation_wrapper(func: &syn::ItemFn) -> bool {
    is_thin_delegation_block(&func.block)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(left: &str, right: &str) -> EquivalenceCheck {
        let l: syn::ItemFn = syn::parse_str(left).unwrap();
        let r: syn::ItemFn = syn::parse_str(right).unwrap();
        let env = PatternEnv::default();
        check_strict_alpha_equivalence(&l, &env, &r, &env)
    }

    /// Compare the first two top-level functions of `file_src` under its file env.
    fn check_in_file(file_src: &str) -> EquivalenceCheck {
        let file = syn::parse_file(file_src).unwrap();
        let env = super::super::resolve::FileImportEnv::from_file(&file).pattern_env();
        let fns: Vec<&syn::ItemFn> = file
            .items
            .iter()
            .filter_map(|i| match i {
                syn::Item::Fn(f) => Some(f),
                _ => None,
            })
            .collect();
        check_strict_alpha_equivalence(fns[0], &env, fns[1], &env)
    }

    fn is_strict(result: &EquivalenceCheck) -> bool {
        matches!(result, EquivalenceCheck::StrictMatch)
    }

    fn rejection(result: &EquivalenceCheck) -> &str {
        match result {
            EquivalenceCheck::NotEquivalent(reason) => reason,
            EquivalenceCheck::StrictMatch => "<strict match>",
            EquivalenceCheck::LiteralOnlyDivergence(_) => "<literal divergence>",
        }
    }

    #[test]
    fn stringify_of_renamed_parameter_is_rejected() {
        let left = "fn a(left: u8) -> &'static str { let _ = left; stringify!(left) }";
        let right = "fn b(right: u8) -> &'static str { let _ = right; stringify!(right) }";
        let result = check(left, right);
        assert!(
            rejection(&result).contains("`stringify!`"),
            "{}",
            rejection(&result)
        );
    }

    #[test]
    fn location_macros_nested_in_allowed_macros_are_rejected() {
        let left = r#"fn a(p: u8) -> String { format!("{} {}", p, line!()) }"#;
        let right = r#"fn b(q: u8) -> String { format!("{} {}", q, line!()) }"#;
        assert!(rejection(&check(left, right)).contains("`line!`"));

        let left = "fn a(p: u8) -> Vec<u8> { std::vec![p, p] }";
        let right = "fn b(q: u8) -> Vec<u8> { std::vec![q, q] }";
        assert!(is_strict(&check(left, right)));
    }

    #[test]
    fn unknown_and_environment_macros_are_rejected() {
        for mac in ["env!(\"HOME\")", "file!()", "module_path!()", "my_macro!()"] {
            let left = format!("fn a(p: u8) -> u8 {{ let _ = {mac}; p }}");
            let right = format!("fn b(q: u8) -> u8 {{ let _ = {mac}; q }}");
            assert!(
                rejection(&check(&left, &right)).contains("pure-macro allowlist"),
                "{mac}"
            );
        }
    }

    #[test]
    fn inner_static_items_are_rejected() {
        let left =
            "fn a() -> &'static AtomicUsize { static X: AtomicUsize = AtomicUsize::new(0); &X }";
        let right =
            "fn b() -> &'static AtomicUsize { static X: AtomicUsize = AtomicUsize::new(0); &X }";
        assert!(rejection(&check(left, right)).contains("nested `static` item"));

        let left = "fn a(p: u8) -> u8 { struct S(u8); S(p).0 }";
        let right = "fn b(q: u8) -> u8 { struct S(u8); S(q).0 }";
        assert!(rejection(&check(left, right)).contains("nested `struct` item"));

        let left = "fn a(p: u8) -> u8 { const K: u8 = 1; p + K }";
        let right = "fn b(q: u8) -> u8 { const K: u8 = 1; q + K }";
        assert!(is_strict(&check(left, right)));
    }

    #[test]
    fn lowercase_const_patterns_are_not_alpha_renamed() {
        let src = "const one: u8 = 1;\nconst two: u8 = 2;\nfn a(x: u8) -> u8 { match x { one => 10, _ => 20 } }\nfn b(y: u8) -> u8 { match y { two => 10, _ => 20 } }\n";
        assert!(!is_strict(&check_in_file(src)));

        let body_consts = "fn a(x: u8) -> u8 { const one: u8 = 1; match x { one => 10, _ => 20 } }\nfn b(y: u8) -> u8 { const two: u8 = 1; match y { two => 10, _ => 20 } }\n";
        assert!(!is_strict(&check_in_file(body_consts)));

        let imported = "use crate::limits::{one, two};\nfn a(x: u8) -> u8 { if let one = x { 10 } else { 20 } }\nfn b(y: u8) -> u8 { if let two = y { 10 } else { 20 } }\n";
        assert!(!is_strict(&check_in_file(imported)));

        // Real bindings are still alpha-renamed.
        let bindings = "fn a(x: Option<u8>) -> u8 { match x { Some(v) => v, None => 0 } }\nfn b(y: Option<u8>) -> u8 { match y { Some(w) => w, None => 0 } }\n";
        assert!(is_strict(&check_in_file(bindings)));
    }

    #[test]
    fn glob_imports_make_refutable_bare_patterns_literal() {
        let src = "use crate::limits::*;\nfn a(x: Option<u8>) -> u8 { match x { Some(v) => v, None => 0 } }\nfn b(y: Option<u8>) -> u8 { match y { Some(w) => w, None => 0 } }\n";
        assert!(!is_strict(&check_in_file(src)));
        let same_names = "use crate::limits::*;\nfn a(x: Option<u8>) -> u8 { match x { Some(v) => v, None => 0 } }\nfn b(y: Option<u8>) -> u8 { match y { Some(v) => v, None => 0 } }\n";
        assert!(is_strict(&check_in_file(same_names)));
    }

    #[test]
    fn unsafe_and_unknown_attributes_are_rejected() {
        for attr in [
            "#[unsafe(no_mangle)]",
            "#[unsafe(export_name = \"x\")]",
            "#[cfg_attr(all(), no_mangle)]",
            "#[no_mangle]",
            "#[track_caller]",
            "#[test]",
            "#[tokio::main]",
        ] {
            let left = format!("{attr} pub fn a(p: u8) -> u8 {{ p + 1 }}");
            let right = format!("{attr} pub fn b(q: u8) -> u8 {{ q + 1 }}");
            let l: syn::ItemFn = match syn::parse_str(&left) {
                Ok(f) => f,
                // Unparseable attributes never reach the planner.
                Err(_) => continue,
            };
            let r: syn::ItemFn = syn::parse_str(&right).unwrap();
            let env = PatternEnv::default();
            let result = check_strict_alpha_equivalence(&l, &env, &r, &env);
            assert!(
                rejection(&result).contains("allowlist"),
                "{attr}: {}",
                rejection(&result)
            );
        }
        let left = "#[inline] #[must_use] pub fn a(p: u8) -> u8 { p + 1 }";
        let right = "#[inline] #[must_use] pub fn b(q: u8) -> u8 { q + 1 }";
        assert!(is_strict(&check(left, right)));
    }

    #[test]
    fn free_identifiers_exclude_bindings_fields_methods_and_generics() {
        let f: syn::ItemFn = syn::parse_str(
            r#"fn f<T: Bound>(x: Wrapper<T>, n: usize) -> Out { let local = helper(x.field, N); let s = S { field: local }; let _ = format!("{local}{CAP}"); s.method::<u8>(); std::mem::drop(n); Out }"#,
        )
        .unwrap();
        let free = free_identifiers(&f, &PatternEnv::default());
        let expected: BTreeSet<String> = [
            "Bound", "CAP", "N", "Out", "S", "Wrapper", "helper", "std", "u8", "usize",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        assert_eq!(free, expected);
        assert!(uses_method_calls(&f));

        let plain: syn::ItemFn = syn::parse_str("fn g(a: u8) -> u8 { a + 1 }").unwrap();
        assert!(!uses_method_calls(&plain));
    }

    #[test]
    fn only_non_prelude_calls_are_potentially_ambiguous() {
        let parse = |src: &str| -> syn::ItemFn { syn::parse_str(src).unwrap() };
        let safe = parse("fn f(v: &[u8]) -> usize { v.len().wrapping_add(v.iter().count()) }");
        assert!(uses_method_calls(&safe));
        assert!(!uses_potentially_ambiguous_trait_calls(&safe));
        assert!(!uses_potentially_ambiguous_trait_calls(&parse(
            "fn g(a: u8) -> u8 { a + 1 }"
        )));
        for src in [
            "fn f(x: &S) { x.helper(); }",
            "fn f(o: &mut String) { let _ = write!(o, \"x\"); }",
            "fn f(x: &S) { Trait::helper(x); }",
        ] {
            assert!(uses_potentially_ambiguous_trait_calls(&parse(src)), "{src}");
        }
    }

    #[test]
    fn shadowed_let_bindings_match_fresh_names() {
        let left = "fn a(p: u8) -> u8 { let x = p; let x = x + 1; x }";
        let right = "fn b(q: u8) -> u8 { let x = q; let y = x + 1; y }";
        assert!(is_strict(&check(left, right)));
    }

    #[test]
    fn block_scoped_shadowing_resolves_to_outer_binding_after_block() {
        let left = "fn a(p: u8) -> u8 { let v = p; { let v = 2u8; let _ = v; } v }";
        let right = "fn b(p: u8) -> u8 { let w = p; { let z = 2u8; let _ = z; } w }";
        assert!(is_strict(&check(left, right)));

        // Returning the inner (shadowing) binding is a different program.
        let wrong = "fn c(p: u8) -> u8 { let w = p; { let z = 2u8; let _ = z; } z }";
        assert!(!is_strict(&check(left, wrong)));
    }

    #[test]
    fn closure_and_match_arm_bindings_shadow_outer_locals() {
        let left = "fn a(p: u8) -> u8 { let v = p; let f = |v: u8| v + 1; match Some(v) { Some(v) => f(v), None => v } }";
        let right = "fn b(p: u8) -> u8 { let w = p; let f = |z: u8| z + 1; match Some(w) { Some(k) => f(k), None => w } }";
        assert!(is_strict(&check(left, right)));

        let wrong = "fn c(p: u8) -> u8 { let w = p; let f = |z: u8| z + 1; match Some(w) { Some(k) => f(w), None => w } }";
        assert!(!is_strict(&check(left, wrong)));
    }

    #[test]
    fn free_identifier_named_like_later_local_is_not_renamed() {
        let left = "fn a(p: u8) -> u8 { let r = helper(p); let helper = 3u8; r + helper }";
        let right = "fn b(p: u8) -> u8 { let r = other(p); let other = 3u8; r + other }";
        assert!(!is_strict(&check(left, right)));
    }

    #[test]
    fn inline_format_captures_track_bindings() {
        let left = r#"fn a(p: u8) -> String { let a = p; let b = 2u8; format!("{a}{}", b) }"#;
        let right = r#"fn b(p: u8) -> String { let b = p; let a = 2u8; format!("{a}{}", b) }"#;
        assert!(!is_strict(&check(left, right)));
    }

    #[test]
    fn shorthand_struct_fields_bind_name_and_resolution() {
        let left = "fn a(p: u8) -> S { let x = p; let z = 2u8; S { x } }";
        let right = "fn b(p: u8) -> S { let z = p; let x = 2u8; S { x } }";
        assert!(!is_strict(&check(left, right)));

        let same = "fn c(q: u8) -> S { let x = q; let w = 2u8; S { x } }";
        assert!(is_strict(&check(left, same)));
    }

    #[test]
    fn if_let_bindings_do_not_leak_into_else_branch() {
        let left = "fn a(p: Option<u8>, d: u8) -> u8 { if let Some(v) = p { v } else { d } }";
        let right = "fn b(q: Option<u8>, e: u8) -> u8 { if let Some(w) = q { w } else { e } }";
        assert!(is_strict(&check(left, right)));
    }

    #[test]
    fn dynamic_format_width_and_precision_captures_are_parsed_and_resolved() {
        assert_eq!(inline_format_captures("{:w$}"), vec!["w"]);
        assert_eq!(inline_format_captures("{:.p$}"), vec!["p"]);
        assert_eq!(inline_format_captures("{x:w$.p$}"), vec!["x", "w", "p"]);
        assert_eq!(inline_format_captures("{:0>w$.p$}"), vec!["w", "p"]);
        assert_eq!(inline_format_captures("{:0w$.p$}"), vec!["w", "p"]);
        assert_eq!(inline_format_captures("{:a<b$.c$}"), vec!["b", "c"]);
        assert_eq!(inline_format_captures("{:}<w$}"), vec!["w"]);
        assert_eq!(inline_format_captures("{:+#0w$.p$x?}"), vec!["w", "p"]);
        assert_eq!(inline_format_captures("{:0>+#0w$.p$x?}"), vec!["w", "p"]);
        assert_eq!(
            inline_format_captures("{{:w$}} {:x} {0:1$.2$}"),
            Vec::<String>::new()
        );

        // Finding #1 repro: swapped locals `w`/`z` captured via `{:w$}` must NOT match.
        let left = r#"fn a(x: u32) -> String { let w = 4usize; let z = 8usize; format!("{:w$} {:z$}", x, x) }"#;
        let right = r#"fn b(y: u32) -> String { let z = 4usize; let w = 8usize; format!("{:w$} {:z$}", y, y) }"#;
        assert!(!is_strict(&check(left, right)));

        // Dynamic precision `{:.p$}` and combined `{val:0>w$.p$}` with swapped locals.
        let left_prec =
            r#"fn a(x: f64) -> String { let p = 2usize; let q = 5usize; format!("{:.p$}", x) }"#;
        let right_prec =
            r#"fn b(y: f64) -> String { let q = 2usize; let p = 5usize; format!("{:.p$}", y) }"#;
        assert!(!is_strict(&check(left_prec, right_prec)));

        // Unbound dynamic width/precision captures show up in `free_identifiers`.
        let f: syn::ItemFn =
            syn::parse_str(r#"fn f(x: f64) -> String { format!("{:0>WIDTH$.PREC$}", x) }"#)
                .unwrap();
        let free = free_identifiers(&f, &PatternEnv::default());
        assert!(free.contains("WIDTH"), "{free:?}");
        assert!(free.contains("PREC"), "{free:?}");
    }

    #[test]
    fn allowed_macro_bodies_are_ast_parsed_for_shorthands_matches_and_named_args() {
        // Finding #2 repro: `vec![Pair { a, b }; 3]` vs `vec![Pair { b, a }; 3]` with swapped locals.
        let left =
            "fn a(x: u8, y: u8) -> Vec<Pair> { let a = x; let b = y; vec![Pair { a, b }; 3] }";
        let right =
            "fn b(x: u8, y: u8) -> Vec<Pair> { let b = x; let a = y; vec![Pair { b, a }; 3] }";
        assert!(!is_strict(&check(left, right)));

        // Swapped bindings with identical shorthand field order also differ.
        let swapped =
            "fn c(x: u8, y: u8) -> Vec<Pair> { let b = x; let a = y; vec![Pair { a, b }; 3] }";
        assert!(!is_strict(&check(left, swapped)));

        // Same bindings and shorthand order match strictly.
        let same =
            "fn d(p: u8, q: u8) -> Vec<Pair> { let a = p; let b = q; vec![Pair { a, b }; 3] }";
        assert!(is_strict(&check(left, same)));

        // `matches!` binds pattern variables visible in the `if` guard.
        let m_left = "fn a(x: Option<u8>) -> bool { matches!(x, Some(v) if v > 0) }";
        let m_right = "fn b(y: Option<u8>) -> bool { matches!(y, Some(w) if w > 0) }";
        assert!(is_strict(&check(m_left, m_right)));

        let m_or_left = "fn a(x: Result<u8, u8>) -> bool { matches!(x, Ok(v) | Err(v) if v > 0) }";
        let m_or_right = "fn b(y: Result<u8, u8>) -> bool { matches!(y, Ok(w) | Err(w) if w > 0) }";
        assert!(is_strict(&check(m_or_left, m_or_right)));

        let m_bad = "fn c(y: Option<u8>, z: u8) -> bool { matches!(y, Some(w) if z > 0) }";
        let m_good = "fn d(x: Option<u8>, t: u8) -> bool { matches!(x, Some(v) if v > 0) }";
        assert!(!is_strict(&check(m_good, m_bad)));

        // Named format arguments preserve label unrenamed while resolving RHS and avoiding false free idents.
        let fmt_l =
            r#"fn a(p: u8) -> String { let val = 9u8; let x = p; format!("{val}", val = x) }"#;
        let fmt_r =
            r#"fn b(q: u8) -> String { let tmp = 9u8; let y = q; format!("{val}", val = y) }"#;
        assert!(is_strict(&check(fmt_l, fmt_r)));
        let fmt_fn: syn::ItemFn = syn::parse_str(fmt_l).unwrap();
        let free = free_identifiers(&fmt_fn, &PatternEnv::default());
        assert!(!free.contains("val"), "{free:?}");

        // Unparseable allowed macro body is rejected instead of falling back to flat token scanning.
        let bad_l = "fn a(x: u8) -> Vec<u8> { vec![x; 2; 3] }";
        let bad_r = "fn b(y: u8) -> Vec<u8> { vec![y; 2; 3] }";
        assert!(
            rejection(&check(bad_l, bad_r)).contains("failed to parse `vec!`"),
            "{}",
            rejection(&check(bad_l, bad_r))
        );
    }

    #[test]
    fn where_clause_free_type_heads_and_deep_macro_paths_are_handled() {
        // Finding #6a: `where Tag: Check<T>` captures `Tag` as a free identifier.
        let f: syn::ItemFn =
            syn::parse_str("fn f<T>(_x: T) -> usize where Tag: Check<T> { 42 }").unwrap();
        let free = free_identifiers(&f, &PatternEnv::default());
        assert!(free.contains("Tag"), "{free:?}");
        assert!(free.contains("Check"), "{free:?}");
        assert!(!free.contains("T"), "{free:?}");

        // Finding #6b: arbitrary-depth macro paths inside macro bodies are reconstructed fully.
        let deep_l = r#"fn a(p: u8) -> String { format!("{:?}", my_crate::std::vec![p]) }"#;
        let deep_r = r#"fn b(q: u8) -> String { format!("{:?}", my_crate::std::vec![q]) }"#;
        let deep_res = check(deep_l, deep_r);
        let msg = rejection(&deep_res);
        assert!(msg.contains("`my_crate::std::vec!`"), "{msg}");

        let leading_l = r#"fn a(p: u8) -> String { format!("{:?}", ::vec![p]) }"#;
        let leading_r = r#"fn b(q: u8) -> String { format!("{:?}", ::vec![q]) }"#;
        let leading_res = check(leading_l, leading_r);
        let msg = rejection(&leading_res);
        assert!(msg.contains("`::vec!`"), "{msg}");

        // Rooted `::std::vec!` remains allowed.
        let std_l = r#"fn a(p: u8) -> String { format!("{:?}", ::std::vec![p]) }"#;
        let std_r = r#"fn b(q: u8) -> String { format!("{:?}", ::std::vec![q]) }"#;
        assert!(is_strict(&check(std_l, std_r)));
    }

    #[test]
    fn semantic_equivalence_matches_ascii_lower_hex_idioms_and_local_consts() {
        let idioms = [
            "fn a(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }",
            "fn b(s: &str) -> bool { s.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) }",
            "fn c(s: &str) -> bool { s.bytes().all(|x| x.is_ascii_hexdigit() && !x.is_ascii_uppercase()) }",
            "fn d(s: &str) -> bool { s.bytes().all(|b| (b'0'..=b'9').contains(&b) || (b'a'..=b'f').contains(&b)) }",
            "fn e(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f')) }",
        ];
        for other in &idioms[1..] {
            assert!(is_strict(&check(idioms[0], other)), "{other}");
        }

        // Char variants match each other, too.
        let c1 = "fn a(c: char) -> bool { c.is_ascii_digit() || ('a'..='f').contains(&c) }";
        let c2 = "fn b(ch: char) -> bool { matches!(ch, '0'..='9' | 'a'..='f') }";
        let c3 = "fn c(x: char) -> bool { !x.is_ascii_uppercase() && x.is_ascii_hexdigit() }";
        assert!(is_strict(&check(c1, c2)));
        assert!(is_strict(&check(c1, c3)));

        // Local primitive const inlining via `check_semantic_equivalence`.
        let file_l = syn::parse_file(
            "const BLAKE3_HEX_LEN: usize = 64;\nconst PREFIX: &str = \"blake3:\";\nfn a(s: &str) -> bool { s.strip_prefix(PREFIX).is_some_and(|h| h.len() == BLAKE3_HEX_LEN) }\n",
        )
        .unwrap();
        let file_r = syn::parse_file(
            "fn b(s: &str) -> bool { s.strip_prefix(\"blake3:\").is_some_and(|h| h.len() == 64) }\n",
        )
        .unwrap();
        let env_l = super::super::resolve::FileImportEnv::from_file(&file_l).pattern_env();
        let env_r = super::super::resolve::FileImportEnv::from_file(&file_r).pattern_env();
        let consts_l = crate::normalize::collect_primitive_consts(&file_l.items);
        let consts_r = crate::normalize::collect_primitive_consts(&file_r.items);
        let syn::Item::Fn(fn_l) = &file_l.items[2] else {
            panic!("expected fn");
        };
        let syn::Item::Fn(fn_r) = &file_r.items[0] else {
            panic!("expected fn");
        };
        assert!(is_strict(&check_semantic_equivalence(
            fn_l, &env_l, &consts_l, fn_r, &env_r, &consts_r
        )));
    }

    #[test]
    fn const_int_types_are_enforced_in_semantic_equivalence() {
        let check_files = |left_src: &str, right_src: &str| -> EquivalenceCheck {
            let file_l = syn::parse_file(left_src).unwrap();
            let file_r = syn::parse_file(right_src).unwrap();
            let env_l = super::super::resolve::FileImportEnv::from_file(&file_l).pattern_env();
            let env_r = super::super::resolve::FileImportEnv::from_file(&file_r).pattern_env();
            let consts_l = crate::normalize::collect_primitive_consts(&file_l.items);
            let consts_r = crate::normalize::collect_primitive_consts(&file_r.items);
            let fn_l = file_l
                .items
                .iter()
                .find_map(|i| match i {
                    syn::Item::Fn(f) => Some(f),
                    _ => None,
                })
                .unwrap();
            let fn_r = file_r
                .items
                .iter()
                .find_map(|i| match i {
                    syn::Item::Fn(f) => Some(f),
                    _ => None,
                })
                .unwrap();
            check_semantic_equivalence(fn_l, &env_l, &consts_l, fn_r, &env_r, &consts_r)
        };

        // Mismatched integer const types (`u8` vs `u16` or untyped `i32` literal) must NOT match.
        let u8_not = "const A: u8 = 1;\nfn f() -> u32 { (!A) as u32 }\n";
        let u16_not = "const B: u16 = 1;\nfn g() -> u32 { (!B) as u32 }\n";
        let untyped_not = "fn h() -> u32 { (!1) as u32 }\n";
        let u8_suffixed_not = "fn h2() -> u32 { (!1u8) as u32 }\n";
        let u8_other = "const C: u8 = 1;\nfn k() -> u32 { (!C) as u32 }\n";
        assert!(!is_strict(&check_files(u8_not, u16_not)));
        assert!(!is_strict(&check_files(u8_not, untyped_not)));
        assert!(is_strict(&check_files(u8_not, u8_suffixed_not)));
        assert!(is_strict(&check_files(u8_not, u8_other)));

        // Untyped `let v = STEP;` must not equate `u8` with `u32` or untyped `1`.
        let step_u8 =
            "const STEP: u8 = 1;\nfn f() -> u32 { let v = STEP; v.wrapping_add(100) as u32 }\n";
        let step_u32 =
            "const STEP: u32 = 1;\nfn g() -> u32 { let v = STEP; v.wrapping_add(100) as u32 }\n";
        let step_untyped = "fn h() -> u32 { let v = 1; v.wrapping_add(100) as u32 }\n";
        assert!(!is_strict(&check_files(step_u8, step_u32)));
        assert!(!is_strict(&check_files(step_u8, step_untyped)));

        // Signed negative consts: `i8` vs `i16` or untyped `(-1) as i32` must NOT match.
        let neg_i8 = "const N: i8 = -1;\nfn f() -> i32 { N as i32 }\n";
        let neg_i16 = "const N: i16 = -1;\nfn g() -> i32 { N as i32 }\n";
        let neg_untyped = "fn h() -> i32 { (-1) as i32 }\n";
        assert!(!is_strict(&check_files(neg_i8, neg_i16)));
        assert!(!is_strict(&check_files(neg_i8, neg_untyped)));

        // Type-fixed comparisons against `.len()` (`usize`) and typed parameters STILL match.
        let len_const = "const LEN: usize = 64;\nfn a(s: &str) -> bool { s.len() == LEN }\n";
        let len_lit = "fn b(s: &str) -> bool { s.len() == 64 }\n";
        let len_suffixed = "fn c(s: &str) -> bool { s.len() == 64usize }\n";
        assert!(is_strict(&check_files(len_const, len_lit)));
        assert!(is_strict(&check_files(len_const, len_suffixed)));

        let param_const = "const TARGET: u32 = 42;\nfn a(n: u32) -> bool { n == TARGET }\n";
        let param_lit = "fn b(n: u32) -> bool { n == 42 }\n";
        assert!(is_strict(&check_files(param_const, param_lit)));
    }

    #[test]
    fn std_safe_methods_rejects_turbofish_assoc_calls_and_assoc_consts() {
        let parse = |src: &str| -> syn::ItemFn { syn::parse_str(src).unwrap() };
        for unsafe_src in [
            "fn f(x: &S) { MyType::trait_fn::<u8>(x); }",
            "fn f() -> usize { MyType::ASSOC }",
            "fn f() -> usize { Foo::<u8>::ASSOC }",
            "fn f() -> usize { u8::ASSOC }",
            "fn f(x: u8) -> u8 { u8::ext::<u8>(x) }",
            "fn f() -> Vec<u8> { Vec::new::<u8>() }",
        ] {
            let func = parse(unsafe_src);
            assert!(
                !all_called_methods_are_std_safe(&func),
                "expected non-safe for `{unsafe_src}`"
            );
            assert!(
                uses_potentially_ambiguous_trait_calls(&func),
                "expected ambiguous trait call for `{unsafe_src}`"
            );
        }
        assert!(all_called_methods_are_std_safe(&parse(
            "fn f() -> Vec<u8> { Vec::new() }"
        )));
        assert!(all_called_methods_are_std_safe(&parse(
            "fn f(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_digit()) }"
        )));
    }

    #[test]
    fn thin_delegation_wrapper_detects_forwarding_calls_and_rejects_logic() {
        let parse = |src: &str| -> syn::ItemFn { syn::parse_str(src).unwrap() };
        for wrapper in [
            "pub fn a(x: u32, y: u32) -> u32 { vein_shared::f(x, 16, y) }",
            "pub fn a(x: u32) -> u32 { return crate::vein_shared::f(x, \"hi\", -1); }",
            "pub fn a(x: &[u8]) -> usize { self::sum_a(x) }",
            "pub fn a(x: u32, y: &mut u32) -> u32 { helper(&x, &mut y, true) }",
            "pub async unsafe fn a(x: usize) -> usize { unsafe { self::run_a(x) }.await }",
            "pub fn a<K, V>(x: &BTreeMap<K, V>) -> usize { crate::vein_shared::merge::<K, V>(x) }",
            "fn a(x: u32) -> u32 { helper(x) }",
        ] {
            assert!(
                is_thin_delegation_wrapper(&parse(wrapper)),
                "expected thin delegation wrapper: `{wrapper}`"
            );
        }
        for non_wrapper in [
            "fn a(x: u32) -> u32 { x + 1 }",
            "fn a(x: u32) -> u32 { helper(x + 1) }",
            "fn a(x: u32) -> u32 { let y = x; helper(y) }",
            "fn a(x: u32) -> u32 { if x > 0 { helper(x) } else { 0 } }",
            "fn a(x: u32) -> u32 { helper(other(x)) }",
            "fn a(x: u32) -> u32 { helper(|v| v + x) }",
            "fn a(x: u32) -> u32 { loop { break helper(x); } }",
            "fn a(x: &[u8]) -> usize { x.len() }",
        ] {
            assert!(
                !is_thin_delegation_wrapper(&parse(non_wrapper)),
                "expected non-wrapper: `{non_wrapper}`"
            );
        }
    }
}
