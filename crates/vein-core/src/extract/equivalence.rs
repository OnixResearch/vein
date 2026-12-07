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

fn check_signatures(left: &syn::ItemFn, right: &syn::ItemFn) -> Result<(), String> {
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

/// Compare two top-level functions under scope-aware strict alpha-equivalence.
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
    let left_norm = match strict_normalize_body(left, &left_env) {
        Ok(n) => n,
        Err(e) => return EquivalenceCheck::NotEquivalent(e),
    };
    let right_norm = match strict_normalize_body(right, &right_env) {
        Ok(n) => n,
        Err(e) => return EquivalenceCheck::NotEquivalent(e),
    };

    if left_norm.tokens_with_literals == right_norm.tokens_with_literals {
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
        if !diffs.is_empty() {
            return EquivalenceCheck::LiteralOnlyDivergence(diffs);
        }
    }

    EquivalenceCheck::NotEquivalent(
        "free identifiers, method calls, or control flow differ under strict alpha-equivalence"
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

/// Normalized token streams of one function body.
#[derive(Default)]
struct StrictNormalizedBody {
    tokens_with_literals: Vec<String>,
    tokens_without_literals: Vec<String>,
    literals: Vec<String>,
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
fn inline_format_captures(text: &str) -> Vec<String> {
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
                    format!(
                        "body uses macro `{path_str}!`, whose syntax cannot be parsed as AST"
                    )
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
                    self.out.tokens_with_literals.push(format!("LIT:{s}"));
                    self.out.tokens_without_literals.push("$LIT".to_owned());
                    self.out.literals.push(s);
                    if let Some(captures) = self.resolved.get(&span_key(lit.span())) {
                        self.push(captures.clone());
                    }
                }
                TokenTree::Ident(id) => {
                    let token = self.normalize_ident(id, &IdentContext::at(&trees, idx));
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

/// Resolve every bound identifier of `func` (parameters and locals).
fn resolve_bindings(func: &syn::ItemFn, env: &PatternEnv) -> ScopeResolver {
    let mut resolver = ScopeResolver {
        env: env.clone(),
        ..ScopeResolver::default()
    };
    resolver.push_scope();
    let mut arg_idx = 0usize;
    for input in &func.sig.inputs {
        if let syn::FnArg::Typed(pat_ty) = input
            && let syn::Pat::Ident(pat_ident) = pat_ty.pat.as_ref()
        {
            resolver.bind(&pat_ident.ident, format!("$arg{arg_idx}"), false);
            arg_idx += 1;
        }
    }
    resolver.visit_block(&func.block);
    resolver
}

fn strict_normalize_body(
    func: &syn::ItemFn,
    env: &PatternEnv,
) -> Result<StrictNormalizedBody, String> {
    let resolver = resolve_bindings(func, env);
    if let Some(err) = resolver.unparseable_macro {
        return Err(err);
    }
    let mut ctx = StrictNormContext {
        self_fn_name: func.sig.ident.to_string(),
        resolved: &resolver.resolved,
        out: StrictNormalizedBody::default(),
    };
    ctx.walk(func.block.to_token_stream());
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

/// Whether `func` may call a trait method that needs a trait import in scope: `.m(..)`,
/// `.m::<..>(..)`, `Type::m(..)` calls, or `write!`/`writeln!`.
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
                let macro_write = ctx.next_is_bang && (id == "write" || id == "writeln");
                macro_write
                    || (ctx.prev_is_dot && (next_is_call || ctx.next_is_path))
                    || (ctx.prev_is_path && next_is_call)
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => false,
        })
    }
    scan(func.block.to_token_stream())
}

/// Whether `func` makes a call whose resolution may depend on a non-prelude trait import:
/// it calls methods ([`uses_method_calls`]) and at least one call or macro falls outside
/// the guaranteed inherent/prelude set ([`crate::semantic::all_called_methods_are_safe`]).
pub(super) fn uses_potentially_ambiguous_trait_calls(func: &syn::ItemFn) -> bool {
    uses_method_calls(func) && !crate::semantic::all_called_methods_are_safe(func)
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
        assert!(!uses_potentially_ambiguous_trait_calls(&parse("fn g(a: u8) -> u8 { a + 1 }")));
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
        assert_eq!(inline_format_captures("{{:w$}} {:x} {0:1$.2$}"), Vec::<String>::new());

        // Finding #1 repro: swapped locals `w`/`z` captured via `{:w$}` must NOT match.
        let left = r#"fn a(x: u32) -> String { let w = 4usize; let z = 8usize; format!("{:w$} {:z$}", x, x) }"#;
        let right = r#"fn b(y: u32) -> String { let z = 4usize; let w = 8usize; format!("{:w$} {:z$}", y, y) }"#;
        assert!(!is_strict(&check(left, right)));

        // Dynamic precision `{:.p$}` and combined `{val:0>w$.p$}` with swapped locals.
        let left_prec = r#"fn a(x: f64) -> String { let p = 2usize; let q = 5usize; format!("{:.p$}", x) }"#;
        let right_prec = r#"fn b(y: f64) -> String { let q = 2usize; let p = 5usize; format!("{:.p$}", y) }"#;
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
        let left = "fn a(x: u8, y: u8) -> Vec<Pair> { let a = x; let b = y; vec![Pair { a, b }; 3] }";
        let right = "fn b(x: u8, y: u8) -> Vec<Pair> { let b = x; let a = y; vec![Pair { b, a }; 3] }";
        assert!(!is_strict(&check(left, right)));

        // Swapped bindings with identical shorthand field order also differ.
        let swapped = "fn c(x: u8, y: u8) -> Vec<Pair> { let b = x; let a = y; vec![Pair { a, b }; 3] }";
        assert!(!is_strict(&check(left, swapped)));

        // Same bindings and shorthand order match strictly.
        let same = "fn d(p: u8, q: u8) -> Vec<Pair> { let a = p; let b = q; vec![Pair { a, b }; 3] }";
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
        let fmt_l = r#"fn a(p: u8) -> String { let val = 9u8; let x = p; format!("{val}", val = x) }"#;
        let fmt_r = r#"fn b(q: u8) -> String { let tmp = 9u8; let y = q; format!("{val}", val = y) }"#;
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
}
