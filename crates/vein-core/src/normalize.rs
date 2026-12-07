//! Scope-aware alpha-normalizing Rust AST extractor powered by `syn`.
//!
//! Only identifiers that resolve to a *binding* (function parameter or local) are
//! alpha-renamed, using a lexical scope stack: parameters become `$p0`, `$p1`, ...
//! and locals (including closure parameters, `for`/`if let`/`while let`/`match`
//! bindings) become `$l0`, `$l1`, ... in binding order. Shadowing introduces a
//! fresh name. Everything else is preserved verbatim: method names, field
//! accesses, path segments, macro names, free functions, constants, and types.
//! A bare identifier pattern naming a visible `const`/`static`/unit-struct item
//! (declared in the file, an enclosing module, or an enclosing block) is a path
//! pattern, not a binding, so it keeps its name even when lowercase.
//! Calls back into the unit's own function become `$SELF_FN`.
//!
//! Two streams are produced per unit:
//! - *strict*: literals kept exactly (`LIT:<text>`);
//! - *literal-abstracted*: literals replaced by typed holes (`$STR`, `$INT`,
//!   `$FLOAT`, `$CHAR`, `$BOOL`).
//!
//! Doc attributes are dropped everywhere so comments never perturb hashes.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, Ident, TokenStream, TokenTree};
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::visit::Visit;

use crate::macro_ast::{FormatMacroArg, ParsedMacroBody, parse_known_macro};
use crate::types::{TypeShape, extract_type_shapes};

/// Granularity of an extracted code unit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UnitKind {
    Function,
    Method,
    File,
    Block,
}

/// Kind of a declared domain type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TypeDeclKind {
    Struct,
    Enum,
    Trait,
}

/// One extracted, alpha-normalized code unit ready for shingle indexing.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ExtractedUnit {
    pub kind: UnitKind,
    pub symbol_name: String,
    pub start_line: usize,
    pub end_line: usize,
    pub line_count: usize,
    /// Scope-aware, literal-abstracted tokens (used for shingling).
    pub normalized_tokens: Vec<String>,
    /// Equal to `literal_blake3`.
    pub blake3_hex: String,
    /// Scope-aware tokens with exact literals (`LIT:...`).
    pub strict_tokens: Vec<String>,
    /// BLAKE3 hex of `strict_tokens`.
    pub strict_blake3: String,
    /// BLAKE3 hex of the literal-abstracted token stream.
    pub literal_blake3: String,
    /// `#[test]`-like attribute, `#[cfg(test)]`, or nested in a `#[cfg(test)]` item.
    pub is_test: bool,
}

/// One declared domain type (`struct`, `enum`, or `trait`).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct TypeDecl {
    pub kind: TypeDeclKind,
    pub name: String,
    pub line: usize,
}

/// Result of parsing and extracting one Rust source file.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct FileExtraction {
    pub units: Vec<ExtractedUnit>,
    pub type_decls: Vec<TypeDecl>,
    pub type_shapes: Vec<TypeShape>,
}

// ---------------------------------------------------------------------------
// Legacy scope-unaware token normalizer
// ---------------------------------------------------------------------------

const RUST_KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum",
    "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move",
    "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true",
    "type", "unsafe", "use", "where", "while",
    // Common std types/constructors kept as structural anchors
    "Option", "Some", "None", "Result", "Ok", "Err", "Vec", "String", "str", "Box", "Arc",
    "BTreeMap", "BTreeSet", "HashMap", "HashSet", "Path", "PathBuf", "u8", "u16", "u32", "u64",
    "usize", "i32", "i64", "f32", "f64", "bool",
];

/// Scope-unaware token-level normalizer for raw `TokenStream`s without an AST.
///
/// Lowercase non-keyword identifiers are mapped in order of first appearance to
/// `$v0`, `$v1`, ..., except identifiers that are syntactically names rather
/// than bindings: after `.` (methods/fields), adjacent to `::` (path segments),
/// or before `!` (macros). Literals become `$STR` or `$LIT`. Extraction itself
/// uses the scope-aware normalizer; this is kept for callers holding only tokens.
pub fn normalize_token_stream(stream: TokenStream) -> Vec<String> {
    let mut out = Vec::new();
    let mut locals: BTreeMap<String, String> = BTreeMap::new();
    walk_legacy(stream, &mut locals, &mut out);
    out
}

fn walk_legacy(stream: TokenStream, locals: &mut BTreeMap<String, String>, out: &mut Vec<String>) {
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    for (i, tt) in tokens.iter().enumerate() {
        match tt {
            TokenTree::Group(g) => {
                let (open, close) = delimiter_strs(g.delimiter());
                push_nonempty(out, open);
                walk_legacy(g.stream(), locals, out);
                push_nonempty(out, close);
            }
            TokenTree::Ident(id) => {
                let s = id.to_string();
                let is_name_position = follows_dot(&tokens, i)
                    || follows_path_sep(&tokens, i)
                    || precedes_path_sep_or_bang(&tokens, i);
                if RUST_KEYWORDS.contains(&s.as_str())
                    || is_name_position
                    || s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                {
                    out.push(s);
                } else {
                    let next_idx = locals.len();
                    let norm = locals
                        .entry(s)
                        .or_insert_with(|| format!("$v{next_idx}"))
                        .clone();
                    out.push(norm);
                }
            }
            TokenTree::Punct(p) => out.push(p.as_char().to_string()),
            TokenTree::Literal(lit) => {
                let s = lit.to_string();
                if s.starts_with('"') || s.starts_with("r\"") || s.starts_with("r#") || s.starts_with("b\"") {
                    out.push("$STR".to_owned());
                } else {
                    out.push("$LIT".to_owned());
                }
            }
        }
    }
}

fn delimiter_strs(d: Delimiter) -> (&'static str, &'static str) {
    match d {
        Delimiter::Parenthesis => ("(", ")"),
        Delimiter::Brace => ("{", "}"),
        Delimiter::Bracket => ("[", "]"),
        Delimiter::None => ("", ""),
    }
}

fn push_nonempty(out: &mut Vec<String>, s: &str) {
    if !s.is_empty() {
        out.push(s.to_owned());
    }
}

fn is_punct(tt: Option<&TokenTree>, ch: char) -> bool {
    matches!(tt, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

/// Token `i` is preceded by a single `.` (not part of `..`).
fn follows_dot(tokens: &[TokenTree], i: usize) -> bool {
    i >= 1
        && is_punct(tokens.get(i - 1), '.')
        && !(i >= 2 && is_punct(tokens.get(i - 2), '.'))
}

fn follows_path_sep(tokens: &[TokenTree], i: usize) -> bool {
    i >= 2 && is_punct(tokens.get(i - 1), ':') && is_punct(tokens.get(i - 2), ':')
}

fn precedes_path_sep_or_bang(tokens: &[TokenTree], i: usize) -> bool {
    is_punct(tokens.get(i + 1), '!')
        || (is_punct(tokens.get(i + 1), ':') && is_punct(tokens.get(i + 2), ':'))
}

pub(crate) fn hash_tokens(tokens: &[String]) -> String {
    let mut hasher = blake3::Hasher::new();
    for t in tokens {
        hasher.update(t.as_bytes());
        hasher.update(&[0x1f]);
    }
    hasher.finalize().to_hex().to_string()
}

// ---------------------------------------------------------------------------
// Test-context detection
// ---------------------------------------------------------------------------

/// `true` if `attrs` mark an item as test-only: `#[test]`, `#[tokio::test]` (any
/// attribute whose last path segment is `test`), or a `#[cfg(...)]` predicate
/// that can only hold under `cfg(test)`.
pub(crate) fn attrs_mark_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        let path = attr.path();
        if path.is_ident("cfg") {
            return attr
                .parse_args::<syn::Meta>()
                .is_ok_and(|meta| cfg_requires_test(&meta));
        }
        path.segments.last().is_some_and(|seg| seg.ident == "test")
    })
}

fn cfg_requires_test(meta: &syn::Meta) -> bool {
    match meta {
        syn::Meta::Path(p) => p.is_ident("test"),
        syn::Meta::List(list) => {
            let Ok(children) =
                list.parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
            else {
                return false;
            };
            if list.path.is_ident("all") {
                children.iter().any(cfg_requires_test)
            } else if list.path.is_ident("any") {
                !children.is_empty() && children.iter().all(cfg_requires_test)
            } else {
                false
            }
        }
        syn::Meta::NameValue(_) => false,
    }
}

// ---------------------------------------------------------------------------
// Scope resolution
// ---------------------------------------------------------------------------

const SELF_FN: &str = "$SELF_FN";

/// Identity of one identifier token in its source file.
type SpanKey = (usize, usize, String);

fn span_key(ident: &Ident) -> SpanKey {
    let start = ident.span().start();
    (start.line, start.column, ident.to_string())
}

#[derive(Debug, Clone)]
enum Rewrite {
    /// Replace the identifier with a canonical binding name.
    Replace(String),
    /// Shorthand field `Foo { x }`: emit the pinned field name plus the binding.
    Shorthand { field: String, binding: String },
}

/// Resolves every binding use inside one unit to its canonical name, keyed by
/// the identifier's source position.
#[derive(Default)]
struct Resolver {
    scopes: Vec<BTreeMap<String, String>>,
    /// Lexical stack of item names a bare identifier pattern resolves to instead of
    /// binding (see [`pattern_item_names`]). Unlike `scopes`, it stays visible
    /// inside nested items.
    item_consts: Vec<BTreeSet<String>>,
    next_param: usize,
    next_local: usize,
    binding_params: bool,
    self_fn: Option<String>,
    rewrites: BTreeMap<SpanKey, Rewrite>,
}

impl Resolver {
    fn new(self_fn: Option<String>, item_consts: Vec<BTreeSet<String>>) -> Self {
        Self {
            self_fn,
            item_consts,
            ..Self::default()
        }
    }

    fn lookup(&self, name: &str) -> Option<&String> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name))
    }

    fn fresh(&mut self) -> String {
        if self.binding_params {
            let n = self.next_param;
            self.next_param += 1;
            format!("$p{n}")
        } else {
            let n = self.next_local;
            self.next_local += 1;
            format!("$l{n}")
        }
    }

    fn with_scope(&mut self, f: impl FnOnce(&mut Self)) {
        self.scopes.push(BTreeMap::new());
        f(self);
        self.scopes.pop();
    }

    /// Run `f` with `items`' pattern-resolvable names in scope.
    fn with_items<'a>(&mut self, items: impl IntoIterator<Item = &'a syn::Item>, f: impl FnOnce(&mut Self)) {
        self.item_consts.push(pattern_item_names(items));
        f(self);
        self.item_consts.pop();
    }

    /// `true` if a bare identifier pattern `name` resolves to a visible item, not a
    /// fresh binding.
    fn names_pattern_item(&self, name: &str) -> bool {
        self.lookup(name).is_none() && self.item_consts.iter().any(|set| set.contains(name))
    }

    /// Run `f` in an item context that cannot see enclosing locals and numbers
    /// its own bindings from zero.
    fn isolated(&mut self, f: impl FnOnce(&mut Self)) {
        let scopes = std::mem::take(&mut self.scopes);
        let counters = (self.next_param, self.next_local, self.binding_params);
        (self.next_param, self.next_local, self.binding_params) = (0, 0, false);
        f(self);
        self.scopes = scopes;
        (self.next_param, self.next_local, self.binding_params) = counters;
    }

    /// Bind every name introduced by `pat` into the innermost scope.
    fn bind_pattern(&mut self, pat: &syn::Pat) {
        let mut pending = BTreeMap::new();
        self.collect_bindings(pat, &mut pending);
        match self.scopes.last_mut() {
            Some(top) => top.extend(pending),
            None => self.scopes.push(pending),
        }
    }

    fn bind_ident(&mut self, ident: &Ident, pending: &mut BTreeMap<String, String>) -> String {
        let name = ident.to_string();
        // Or-patterns (`A(x) | B(x)`) bind the same name once.
        if let Some(existing) = pending.get(&name) {
            return existing.clone();
        }
        let canon = self.fresh();
        pending.insert(name, canon.clone());
        canon
    }

    fn collect_bindings(&mut self, pat: &syn::Pat, pending: &mut BTreeMap<String, String>) {
        match pat {
            syn::Pat::Ident(pi) => {
                let bare = pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none();
                let item_path = bare && self.names_pattern_item(&pi.ident.to_string());
                if is_binding_name(&pi.ident) && !item_path {
                    let canon = self.bind_ident(&pi.ident, pending);
                    self.rewrites.insert(span_key(&pi.ident), Rewrite::Replace(canon));
                }
                if let Some((_, sub)) = &pi.subpat {
                    self.collect_bindings(sub, pending);
                }
            }
            syn::Pat::Struct(ps) => {
                for field in &ps.fields {
                    if field.colon_token.is_none()
                        && let syn::Pat::Ident(pi) = &*field.pat
                        && !self.names_pattern_item(&pi.ident.to_string())
                    {
                        let binding = self.bind_ident(&pi.ident, pending);
                        self.rewrites.insert(
                            span_key(&pi.ident),
                            Rewrite::Shorthand {
                                field: pi.ident.to_string(),
                                binding,
                            },
                        );
                    } else {
                        self.collect_bindings(&field.pat, pending);
                    }
                }
            }
            syn::Pat::TupleStruct(p) => p.elems.iter().for_each(|e| self.collect_bindings(e, pending)),
            syn::Pat::Tuple(p) => p.elems.iter().for_each(|e| self.collect_bindings(e, pending)),
            syn::Pat::Slice(p) => p.elems.iter().for_each(|e| self.collect_bindings(e, pending)),
            syn::Pat::Or(p) => p.cases.iter().for_each(|e| self.collect_bindings(e, pending)),
            syn::Pat::Paren(p) => self.collect_bindings(&p.pat, pending),
            syn::Pat::Reference(p) => self.collect_bindings(&p.pat, pending),
            syn::Pat::Type(p) => self.collect_bindings(&p.pat, pending),
            // Literals, ranges, paths, wildcards, rest, macros: no bindings.
            _ => {}
        }
    }

    fn visit_fn_like(&mut self, sig: &syn::Signature, body: Option<&syn::Block>) {
        self.isolated(|r| {
            r.with_scope(|r| {
                r.binding_params = true;
                for input in &sig.inputs {
                    if let syn::FnArg::Typed(pt) = input {
                        r.bind_pattern(&pt.pat);
                    }
                }
                r.binding_params = false;
                if let Some(block) = body {
                    r.visit_block(block);
                }
            });
        });
    }

    fn is_self_fn(&self, ident: &Ident) -> bool {
        self.self_fn.as_deref().is_some_and(|name| ident == name)
    }

    /// Visit an AST-parsed standard macro body so struct shorthands, `vec![elem; len]`,
    /// `matches!` pattern guards, and named format arguments are resolved accurately.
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
                self.with_scope(|r| {
                    r.bind_pattern(pat);
                    if let Some(g) = guard {
                        r.visit_expr(g);
                    }
                });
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

    /// Fallback for macro bodies that are not comma-separated expressions:
    /// rename identifiers that resolve to bindings and are not in name position.
    fn scan_macro_tokens(&mut self, stream: TokenStream) {
        let tokens: Vec<TokenTree> = stream.into_iter().collect();
        for (i, tt) in tokens.iter().enumerate() {
            match tt {
                TokenTree::Group(g) => self.scan_macro_tokens(g.stream()),
                TokenTree::Ident(id) => {
                    if follows_dot(&tokens, i)
                        || follows_path_sep(&tokens, i)
                        || precedes_path_sep_or_bang(&tokens, i)
                    {
                        continue;
                    }
                    if let Some(canon) = self.lookup(&id.to_string()).cloned() {
                        self.rewrites.insert(span_key(id), Rewrite::Replace(canon));
                    }
                }
                TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
    }
}

/// Names declared directly in `items` that a bare identifier pattern resolves to
/// (making it a path pattern rather than a binding): `const` and `static` items and
/// unit structs.
fn pattern_item_names<'a>(items: impl IntoIterator<Item = &'a syn::Item>) -> BTreeSet<String> {
    items
        .into_iter()
        .filter_map(|item| match item {
            syn::Item::Const(c) => Some(c.ident.to_string()),
            syn::Item::Static(s) => Some(s.ident.to_string()),
            syn::Item::Struct(s) if matches!(s.fields, syn::Fields::Unit) => Some(s.ident.to_string()),
            _ => None,
        })
        .collect()
}

fn block_items(block: &syn::Block) -> impl Iterator<Item = &syn::Item> {
    block.stmts.iter().filter_map(|stmt| match stmt {
        syn::Stmt::Item(item) => Some(item),
        _ => None,
    })
}

fn is_binding_name(ident: &Ident) -> bool {
    ident
        .to_string()
        .chars()
        .next()
        .is_some_and(|c| c.is_lowercase() || c == '_')
}

impl<'ast> Visit<'ast> for Resolver {
    fn visit_item(&mut self, node: &'ast syn::Item) {
        self.isolated(|r| syn::visit::visit_item(r, node));
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        self.visit_fn_like(&node.sig, Some(&node.block));
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        self.visit_fn_like(&node.sig, Some(&node.block));
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        self.visit_fn_like(&node.sig, node.default.as_ref());
    }

    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        let items = node.content.iter().flat_map(|(_, items)| items.iter());
        self.with_items(items, |r| syn::visit::visit_item_mod(r, node));
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.with_items(block_items(node), |r| {
            r.with_scope(|r| node.stmts.iter().for_each(|s| r.visit_stmt(s)));
        });
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        // The initializer sees the bindings in scope *before* this `let`.
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.bind_pattern(&node.pat);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.with_scope(|r| {
            node.inputs.iter().for_each(|p| r.bind_pattern(p));
            r.visit_expr(&node.body);
        });
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.with_scope(|r| {
            r.bind_pattern(&node.pat);
            r.visit_block(&node.body);
        });
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        // `if let` bindings are visible in the then-branch only.
        self.with_scope(|r| {
            r.visit_expr(&node.cond);
            r.visit_block(&node.then_branch);
        });
        if let Some((_, else_branch)) = &node.else_branch {
            self.visit_expr(else_branch);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.with_scope(|r| {
            r.visit_expr(&node.cond);
            r.visit_block(&node.body);
        });
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        self.visit_expr(&node.expr);
        self.bind_pattern(&node.pat);
    }

    fn visit_expr_match(&mut self, node: &'ast syn::ExprMatch) {
        self.visit_expr(&node.expr);
        for arm in &node.arms {
            self.with_scope(|r| {
                r.bind_pattern(&arm.pat);
                if let Some((_, guard)) = &arm.guard {
                    r.visit_expr(guard);
                }
                r.visit_expr(&arm.body);
            });
        }
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if node.qself.is_some() || node.path.leading_colon.is_some() {
            return;
        }
        let segments = &node.path.segments;
        let Some(last) = segments.last() else {
            return;
        };
        if segments.len() == 1
            && last.arguments.is_none()
            && let Some(canon) = self.lookup(&last.ident.to_string()).cloned()
        {
            self.rewrites.insert(span_key(&last.ident), Rewrite::Replace(canon));
            return;
        }
        let self_qualified = segments.len() == 2 && segments[0].ident == "Self";
        if (segments.len() == 1 || self_qualified) && self.is_self_fn(&last.ident) {
            self.rewrites
                .insert(span_key(&last.ident), Rewrite::Replace(SELF_FN.to_owned()));
        }
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        self.visit_expr(&node.receiver);
        let receiver_is_self = matches!(&*node.receiver, syn::Expr::Path(p) if p.path.is_ident("self"));
        if receiver_is_self && self.is_self_fn(&node.method) {
            self.rewrites
                .insert(span_key(&node.method), Rewrite::Replace(SELF_FN.to_owned()));
        }
        node.args.iter().for_each(|a| self.visit_expr(a));
    }

    fn visit_field_value(&mut self, node: &'ast syn::FieldValue) {
        if node.colon_token.is_none()
            && let syn::Member::Named(field) = &node.member
            && let Some(binding) = self.lookup(&field.to_string()).cloned()
        {
            self.rewrites.insert(
                span_key(field),
                Rewrite::Shorthand {
                    field: field.to_string(),
                    binding,
                },
            );
            return;
        }
        // The member is a field name: never renamed.
        self.visit_expr(&node.expr);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if let Some(Ok(body)) = parse_known_macro(node) {
            self.visit_parsed_macro(&body);
            return;
        }
        match node.parse_body_with(Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated) {
            Ok(exprs) => exprs.iter().for_each(|e| Visit::visit_expr(self, e)),
            Err(_) => self.scan_macro_tokens(node.tokens.clone()),
        }
    }
}

// ---------------------------------------------------------------------------
// Emission
// ---------------------------------------------------------------------------

/// Normalized token streams and hashes for one unit.
struct NormalizedUnit {
    strict_tokens: Vec<String>,
    literal_tokens: Vec<String>,
}

fn emit_unit(stream: TokenStream, rewrites: &BTreeMap<SpanKey, Rewrite>) -> NormalizedUnit {
    let mut unit = NormalizedUnit {
        strict_tokens: Vec::new(),
        literal_tokens: Vec::new(),
    };
    emit(stream, rewrites, &mut unit);
    unit
}

fn push_both(unit: &mut NormalizedUnit, strict: String, literal: String) {
    unit.strict_tokens.push(strict);
    unit.literal_tokens.push(literal);
}

fn is_doc_attr(group: &proc_macro2::Group) -> bool {
    group.delimiter() == Delimiter::Bracket
        && matches!(group.stream().into_iter().next(), Some(TokenTree::Ident(id)) if id == "doc")
}

fn emit(stream: TokenStream, rewrites: &BTreeMap<SpanKey, Rewrite>, unit: &mut NormalizedUnit) {
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    let mut i = 0;
    while i < tokens.len() {
        // Drop `#[doc ...]` / `#![doc ...]` (doc comments) at any depth.
        if is_punct(tokens.get(i), '#') {
            let bang = usize::from(is_punct(tokens.get(i + 1), '!'));
            if let Some(TokenTree::Group(g)) = tokens.get(i + 1 + bang)
                && is_doc_attr(g)
            {
                i += 2 + bang;
                continue;
            }
        }
        match &tokens[i] {
            TokenTree::Group(g) => {
                let (open, close) = delimiter_strs(g.delimiter());
                if !open.is_empty() {
                    push_both(unit, open.to_owned(), open.to_owned());
                }
                emit(g.stream(), rewrites, unit);
                if !close.is_empty() {
                    push_both(unit, close.to_owned(), close.to_owned());
                }
            }
            TokenTree::Ident(id) => match rewrites.get(&span_key(id)) {
                Some(Rewrite::Replace(canon)) => push_both(unit, canon.clone(), canon.clone()),
                Some(Rewrite::Shorthand { field, binding }) => {
                    push_both(unit, field.clone(), field.clone());
                    push_both(unit, ":".to_owned(), ":".to_owned());
                    push_both(unit, binding.clone(), binding.clone());
                }
                None => {
                    let s = id.to_string();
                    if s == "true" || s == "false" {
                        push_both(unit, format!("LIT:{s}"), "$BOOL".to_owned());
                    } else {
                        push_both(unit, s.clone(), s);
                    }
                }
            },
            TokenTree::Punct(p) => {
                let s = p.as_char().to_string();
                push_both(unit, s.clone(), s);
            }
            TokenTree::Literal(lit) => {
                let text = lit.to_string();
                if follows_dot(&tokens, i) {
                    // Tuple field index (`pair.0`): a field name, not a value.
                    push_both(unit, text.clone(), text);
                } else {
                    push_both(unit, format!("LIT:{text}"), literal_hole(lit).to_owned());
                }
            }
        }
        i += 1;
    }
}

fn literal_hole(lit: &proc_macro2::Literal) -> &'static str {
    match syn::Lit::new(lit.clone()) {
        syn::Lit::Str(_) | syn::Lit::ByteStr(_) | syn::Lit::CStr(_) => "$STR",
        syn::Lit::Byte(_) | syn::Lit::Char(_) => "$CHAR",
        syn::Lit::Int(_) => "$INT",
        syn::Lit::Float(_) => "$FLOAT",
        syn::Lit::Bool(_) => "$BOOL",
        _ => "$LIT",
    }
}

// ---------------------------------------------------------------------------
// File visitor
// ---------------------------------------------------------------------------

struct FileVisitor {
    min_fn_tokens: usize,
    /// Inline module and enclosing function names for symbol qualification.
    path: Vec<String>,
    current_impl: Option<String>,
    current_trait: Option<String>,
    in_test_cfg: usize,
    /// Lexical stack of pattern-resolvable item names (file, modules, blocks).
    item_consts: Vec<BTreeSet<String>>,
    units: Vec<ExtractedUnit>,
    type_decls: Vec<TypeDecl>,
}

/// Source span and identity of one function-like unit.
struct UnitSite {
    kind: UnitKind,
    name: String,
    is_test: bool,
    start_line: usize,
    end_line: usize,
}

impl FileVisitor {
    fn qualify(&self, name: &str) -> String {
        if self.path.is_empty() {
            name.to_owned()
        } else {
            format!("{}::{name}", self.path.join("::"))
        }
    }

    /// Run `f` nested under `segment`, counting it as test context if `is_test`.
    fn nested(&mut self, segment: Option<String>, is_test: bool, f: impl FnOnce(&mut Self)) {
        let pushed = segment.map(|s| self.path.push(s)).is_some();
        self.in_test_cfg += usize::from(is_test);
        f(self);
        self.in_test_cfg -= usize::from(is_test);
        if pushed {
            self.path.pop();
        }
    }

    fn is_test_context(&self, attrs: &[syn::Attribute]) -> bool {
        self.in_test_cfg > 0 || attrs_mark_test(attrs)
    }

    fn record_fn(&mut self, site: UnitSite, sig: &syn::Signature, body: &syn::Block, tokens: TokenStream) {
        let mut resolver = Resolver::new(Some(sig.ident.to_string()), self.item_consts.clone());
        resolver
            .rewrites
            .insert(span_key(&sig.ident), Rewrite::Replace(SELF_FN.to_owned()));
        resolver.visit_fn_like(sig, Some(body));
        let normalized = emit_unit(tokens, &resolver.rewrites);
        if normalized.literal_tokens.len() < self.min_fn_tokens {
            return;
        }
        self.units.push(build_unit(site, normalized));
    }
}

fn build_unit(site: UnitSite, normalized: NormalizedUnit) -> ExtractedUnit {
    let strict_blake3 = hash_tokens(&normalized.strict_tokens);
    let literal_blake3 = hash_tokens(&normalized.literal_tokens);
    let end_line = site.end_line.max(site.start_line);
    ExtractedUnit {
        kind: site.kind,
        symbol_name: site.name,
        start_line: site.start_line,
        end_line,
        line_count: end_line - site.start_line + 1,
        normalized_tokens: normalized.literal_tokens,
        blake3_hex: literal_blake3.clone(),
        strict_tokens: normalized.strict_tokens,
        strict_blake3,
        literal_blake3,
        is_test: site.is_test,
    }
}

fn fn_lines(sig: &syn::Signature, body: &syn::Block) -> (usize, usize) {
    (
        sig.ident.span().start().line,
        body.brace_token.span.close().end().line,
    )
}

impl<'ast> Visit<'ast> for FileVisitor {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        let is_test = attrs_mark_test(&node.attrs);
        let items = node.content.iter().flat_map(|(_, items)| items.iter());
        self.item_consts.push(pattern_item_names(items));
        self.nested(Some(node.ident.to_string()), is_test, |v| {
            syn::visit::visit_item_mod(v, node);
        });
        self.item_consts.pop();
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.item_consts.push(pattern_item_names(block_items(node)));
        syn::visit::visit_block(self, node);
        self.item_consts.pop();
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        let is_test = self.is_test_context(&node.attrs);
        let mut stripped = node.clone();
        stripped.attrs.clear();
        let (start_line, end_line) = fn_lines(&node.sig, &node.block);
        let site = UnitSite {
            kind: UnitKind::Function,
            name: self.qualify(&node.sig.ident.to_string()),
            is_test,
            start_line,
            end_line,
        };
        self.record_fn(site, &node.sig, &node.block, stripped.to_token_stream());
        // Nested items inside the body (helper fns, local impls, types).
        self.nested(Some(node.sig.ident.to_string()), is_test, |v| {
            syn::visit::visit_item_fn(v, node);
        });
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let ty_name = compact_tokens(&node.self_ty);
        let impl_name = match &node.trait_ {
            Some((bang, trait_path, _)) => {
                let neg = if bang.is_some() { "!" } else { "" };
                format!("<{ty_name} as {neg}{}>", compact_tokens(trait_path))
            }
            None => ty_name,
        };
        let prev = self.current_impl.replace(impl_name);
        let is_test = attrs_mark_test(&node.attrs);
        self.nested(None, is_test, |v| syn::visit::visit_item_impl(v, node));
        self.current_impl = prev;
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        let is_test = self.is_test_context(&node.attrs);
        let mut stripped = node.clone();
        stripped.attrs.clear();
        let (start_line, end_line) = fn_lines(&node.sig, &node.block);
        let method = match &self.current_impl {
            Some(ty) => format!("{ty}::{}", node.sig.ident),
            None => node.sig.ident.to_string(),
        };
        let site = UnitSite {
            kind: UnitKind::Method,
            name: self.qualify(&method),
            is_test,
            start_line,
            end_line,
        };
        self.record_fn(site, &node.sig, &node.block, stripped.to_token_stream());
        self.nested(Some(method), is_test, |v| syn::visit::visit_impl_item_fn(v, node));
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        self.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Trait,
            name: node.ident.to_string(),
            line: node.ident.span().start().line,
        });
        let prev = self.current_trait.replace(node.ident.to_string());
        let is_test = attrs_mark_test(&node.attrs);
        self.nested(None, is_test, |v| syn::visit::visit_item_trait(v, node));
        self.current_trait = prev;
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        let Some(body) = &node.default else {
            return;
        };
        let is_test = self.is_test_context(&node.attrs);
        let mut stripped = node.clone();
        stripped.attrs.clear();
        let (start_line, end_line) = fn_lines(&node.sig, body);
        let method = match &self.current_trait {
            Some(tr) => format!("{tr}::{}", node.sig.ident),
            None => node.sig.ident.to_string(),
        };
        let site = UnitSite {
            kind: UnitKind::Method,
            name: self.qualify(&method),
            is_test,
            start_line,
            end_line,
        };
        self.record_fn(site, &node.sig, body, stripped.to_token_stream());
        self.nested(Some(method), is_test, |v| syn::visit::visit_trait_item_fn(v, node));
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        self.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Struct,
            name: node.ident.to_string(),
            line: node.ident.span().start().line,
        });
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        self.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Enum,
            name: node.ident.to_string(),
            line: node.ident.span().start().line,
        });
    }
}

fn compact_tokens<T: ToTokens>(node: &T) -> String {
    node.to_token_stream().to_string().replace(' ', "")
}

/// Extract function/method units, an optional whole-file unit, domain type
/// declarations, and structural type shapes from a parsed `syn::File`.
pub fn extract_syn_file(
    file: &syn::File,
    total_lines: usize,
    min_fn_tokens: usize,
    min_file_tokens: usize,
) -> FileExtraction {
    let file_consts = vec![pattern_item_names(&file.items)];
    let mut visitor = FileVisitor {
        min_fn_tokens,
        path: Vec::new(),
        current_impl: None,
        current_trait: None,
        in_test_cfg: 0,
        item_consts: file_consts.clone(),
        units: Vec::new(),
        type_decls: Vec::new(),
    };
    visitor.visit_file(file);

    // Whole-file unit without `use` items.
    let mut resolver = Resolver::new(None, file_consts);
    let mut file_tokens = TokenStream::new();
    for item in &file.items {
        if !matches!(item, syn::Item::Use(_)) {
            resolver.visit_item(item);
            item.to_tokens(&mut file_tokens);
        }
    }
    let normalized_file = emit_unit(file_tokens, &resolver.rewrites);
    if normalized_file.literal_tokens.len() >= min_file_tokens {
        let lines = total_lines.max(1);
        let site = UnitSite {
            kind: UnitKind::File,
            name: "<file>".to_owned(),
            is_test: false,
            start_line: 1,
            end_line: lines,
        };
        visitor.units.push(build_unit(site, normalized_file));
    }

    FileExtraction {
        units: visitor.units,
        type_decls: visitor.type_decls,
        type_shapes: extract_type_shapes(file),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn units_of(src: &str) -> Vec<ExtractedUnit> {
        let file = syn::parse_file(src).expect("test source parses");
        extract_syn_file(&file, src.lines().count(), 0, usize::MAX).units
    }

    fn only_unit(src: &str) -> ExtractedUnit {
        let mut units = units_of(src);
        assert_eq!(units.len(), 1, "expected exactly one unit in {src}");
        units.remove(0)
    }

    fn unit_named(units: &[ExtractedUnit], name: &str) -> ExtractedUnit {
        units
            .iter()
            .find(|u| u.symbol_name == name)
            .unwrap_or_else(|| {
                let names: Vec<_> = units.iter().map(|u| u.symbol_name.as_str()).collect();
                panic!("no unit named {name}; have {names:?}")
            })
            .clone()
    }

    #[test]
    fn renamed_params_and_locals_hash_identically() {
        let a = only_unit(
            "pub fn total(items: &[u32], bias: u32) -> u32 {
                let mut acc = bias;
                for item in items { acc = acc.wrapping_add(*item); }
                acc
            }",
        );
        let b = only_unit(
            "pub fn sum_all(xs: &[u32], start: u32) -> u32 {
                let mut running = start;
                for x in xs { running = running.wrapping_add(*x); }
                running
            }",
        );
        assert_eq!(a.strict_tokens, b.strict_tokens);
        assert_eq!(a.strict_blake3, b.strict_blake3);
        assert_eq!(a.literal_blake3, b.literal_blake3);
        assert_eq!(a.blake3_hex, a.literal_blake3);
        assert_eq!(a.normalized_tokens, b.normalized_tokens);
        let toks = a.strict_tokens.join(" ");
        assert!(toks.starts_with("pub fn $SELF_FN ( $p0 : & [ u32 ] , $p1 : u32 )"), "{toks}");
        assert!(toks.contains("let mut $l0 = $p1 ;"), "{toks}");
        assert!(toks.contains("for $l1 in $p0"), "{toks}");
    }

    #[test]
    fn differing_literals_split_strict_but_not_literal_hash() {
        let a = only_unit(r#"fn f(x: u32) -> String { if x > 10 { "big".to_owned() } else { format!("{} small", 1.5) } }"#);
        let b = only_unit(r#"fn g(y: u32) -> String { if y > 99 { "huge".to_owned() } else { format!("{} tiny", 2.5) } }"#);
        assert_ne!(a.strict_blake3, b.strict_blake3);
        assert_eq!(a.literal_blake3, b.literal_blake3);
        assert!(a.strict_tokens.contains(&"LIT:10".to_owned()));
        assert!(a.strict_tokens.contains(&"LIT:\"big\"".to_owned()));
        for hole in ["$INT", "$STR", "$FLOAT"] {
            assert!(a.normalized_tokens.contains(&hole.to_owned()), "missing {hole}");
        }

        let c = only_unit("fn f(c: char) -> bool { c == 'a' || true }");
        let d = only_unit("fn f(c: char) -> bool { c == 'b' || false }");
        assert_ne!(c.strict_blake3, d.strict_blake3);
        assert_eq!(c.literal_blake3, d.literal_blake3);
        assert!(c.normalized_tokens.contains(&"$CHAR".to_owned()));
        assert!(c.normalized_tokens.contains(&"$BOOL".to_owned()));
    }

    #[test]
    fn different_methods_fields_paths_and_macros_never_collide() {
        let pairs = [
            ("fn f(a: u8, b: u8) -> u8 { a.wrapping_add(b) }", "fn f(a: u8, b: u8) -> u8 { a.wrapping_sub(b) }"),
            ("fn f(a: &P) -> u8 { a.foo }", "fn f(a: &P) -> u8 { a.bar }"),
            ("fn f(a: &(u8, u8)) -> u8 { a.0 }", "fn f(a: &(u8, u8)) -> u8 { a.1 }"),
            ("fn f(p: &str) { let _ = std::fs::read(p); }", "fn f(p: &str) { let _ = std::fs::write(p); }"),
            ("fn f(x: u8) { println!(\"{}\", x); }", "fn f(x: u8) { eprintln!(\"{}\", x); }"),
            ("fn f(x: u8) -> u8 { helper(x) }", "fn f(x: u8) -> u8 { other_helper(x) }"),
        ];
        for (left, right) in pairs {
            let a = only_unit(left);
            let b = only_unit(right);
            assert_ne!(a.strict_blake3, b.strict_blake3, "{left} vs {right}");
            assert_ne!(a.literal_blake3, b.literal_blake3, "{left} vs {right}");
        }
        let u = only_unit("fn f(p: &str) { let _ = std::fs::read(p); }");
        assert!(u.strict_tokens.join(" ").contains("std : : fs : : read ( $p0 )"));
    }

    #[test]
    fn lexical_shadowing_resolves_to_innermost_binding() {
        let shadowed = only_unit(
            "fn f(x: u32) -> u32 { let x = x + 1; { let x = x * 2; x } }",
        );
        let renamed = only_unit(
            "fn g(a: u32) -> u32 { let b = a + 1; { let c = b * 2; c } }",
        );
        assert_eq!(shadowed.strict_tokens, renamed.strict_tokens);
        assert_eq!(
            shadowed.strict_tokens.join(" "),
            "fn $SELF_FN ( $p0 : u32 ) - > u32 { let $l0 = $p0 + LIT:1 ; { let $l1 = $l0 * LIT:2 ; $l1 } }"
        );

        // After an inner block ends, the outer binding is visible again.
        let outer = only_unit("fn f(x: u32) -> u32 { { let x = 5; let _ = x; } x }");
        let toks = outer.strict_tokens.join(" ");
        assert!(toks.ends_with("{ { let $l0 = LIT:5 ; let _ = $l0 ; } $p0 }"), "{toks}");

        // Returning the outer vs inner binding is a real difference.
        let a = only_unit("fn f(x: u32) -> u32 { let y = x * 2; let _ = y; x }");
        let b = only_unit("fn f(x: u32) -> u32 { let y = x * 2; let _ = y; y }");
        assert_ne!(a.literal_blake3, b.literal_blake3);
    }

    #[test]
    fn closures_matches_and_let_patterns_bind_locally() {
        let a = only_unit(
            "fn f(items: Vec<Option<u32>>, item: u32) -> u32 {
                let total: u32 = items.iter().map(|item| item.unwrap_or(0)).sum();
                match items.first() {
                    Some(Some(v)) if *v > item => total + v,
                    Some(other) | other @ None => { let _ = other; total }
                }
            }",
        );
        let b = only_unit(
            "fn g(values: Vec<Option<u32>>, floor: u32) -> u32 {
                let sum: u32 = values.iter().map(|it| it.unwrap_or(0)).sum();
                match values.first() {
                    Some(Some(n)) if *n > floor => sum + n,
                    Some(rest) | rest @ None => { let _ = rest; sum }
                }
            }",
        );
        assert_eq!(a.strict_tokens, b.strict_tokens);
        let toks = a.strict_tokens.join(" ");
        // Closure param shadows the fn param `item` inside the closure only.
        assert!(toks.contains("| $l0 | $l0 . unwrap_or"), "{toks}");
        assert!(toks.contains("if * $l2 > $p1"), "{toks}");
        // Or-pattern alternatives share one binding.
        assert!(toks.contains("Some ( $l3 ) | $l3 @ None"), "{toks}");

        let c = only_unit(
            "fn f(o: Option<u8>) -> u8 { if let Some(v) = o { v } else { 0 } }",
        );
        let d = only_unit(
            "fn f(o: Option<u8>) -> u8 { let mut it = o; while let Some(v) = it { it = None; let _ = v; } 0 }",
        );
        assert!(c.strict_tokens.join(" ").contains("if let Some ( $l0 ) = $p0 { $l0 }"));
        assert!(d.strict_tokens.join(" ").contains("while let Some ( $l1 ) = $l0"));
    }

    #[test]
    fn macro_arguments_resolve_bindings() {
        let a = only_unit("fn f(name: &str, n: usize) { println!(\"{} {}\", name, n); let v = vec![n; 3]; drop(v); }");
        let b = only_unit("fn f(label: &str, k: usize) { println!(\"{} {}\", label, k); let w = vec![k; 3]; drop(w); }");
        assert_eq!(a.strict_tokens, b.strict_tokens);
        assert!(a.strict_tokens.join(" ").contains("vec ! [ $p1 ; LIT:3 ]"));
    }

    #[test]
    fn shorthand_fields_are_pinned() {
        let x = only_unit("fn f(v: u8) -> Foo { let x = v; Foo { x } }");
        let y = only_unit("fn f(v: u8) -> Foo { let y = v; Foo { y } }");
        assert_ne!(x.strict_blake3, y.strict_blake3);
        assert_ne!(x.literal_blake3, y.literal_blake3);
        assert!(x.strict_tokens.join(" ").contains("Foo { x : $l0 }"));

        // Shorthand and explicit forms of the same binding are equivalent.
        let explicit = only_unit("fn f(v: u8) -> Foo { let z = v; Foo { x: z } }");
        assert_eq!(x.strict_tokens, explicit.strict_tokens);

        let pat_short = only_unit("fn f(p: Foo) -> u8 { let Foo { x } = p; x + 1 }");
        let pat_long = only_unit("fn f(p: Foo) -> u8 { let Foo { x: q } = p; q + 1 }");
        assert_eq!(pat_short.strict_tokens, pat_long.strict_tokens);
        let pat_other = only_unit("fn f(p: Foo) -> u8 { let Foo { y } = p; y + 1 }");
        assert_ne!(pat_short.literal_blake3, pat_other.literal_blake3);
    }

    #[test]
    fn recursion_normalizes_to_self_fn() {
        let a = only_unit("fn fact(n: u64) -> u64 { if n == 0 { 1 } else { n * fact(n - 1) } }");
        let b = only_unit("fn factorial(m: u64) -> u64 { if m == 0 { 1 } else { m * factorial(m - 1) } }");
        assert_eq!(a.strict_blake3, b.strict_blake3);
        assert!(a.strict_tokens.join(" ").contains("$SELF_FN ( $p0 - LIT:1 )"));

        let units = units_of(
            "impl T { fn walk(&self, d: u8) -> u8 { if d == 0 { 0 } else { self.walk(d - 1) + Self::walk(self, d - 1) } } }",
        );
        let walk = unit_named(&units, "T::walk");
        let toks = walk.strict_tokens.join(" ");
        assert!(toks.contains("self . $SELF_FN ( $p0 - LIT:1 )"), "{toks}");
        assert!(toks.contains("Self : : $SELF_FN ( self"), "{toks}");
    }

    #[test]
    fn doc_comments_do_not_perturb_hashes() {
        let a = only_unit("/// Adds one.\n#[inline]\nfn f(x: u8) -> u8 {\n    /// inner\n    let y = x + 1;\n    y\n}");
        let b = only_unit("fn f(x: u8) -> u8 { let y = x + 1; y }");
        assert_eq!(a.strict_blake3, b.strict_blake3);
    }

    #[test]
    fn visitor_names_traits_defaults_nested_items_and_tests() {
        let src = r#"
            trait Greet {
                fn hello(&self) -> String { format!("hi {}", self.name()) }
                fn name(&self) -> String;
            }
            struct Foo;
            impl Foo { fn run(&self) -> u8 { 1 } }
            impl Greet for Foo { fn name(&self) -> String { "foo".into() } }
            mod inner {
                pub fn helper(x: u8) -> u8 { fn nested(y: u8) -> u8 { y } nested(x) }
            }
            #[cfg(not(test))]
            fn prod_only() {}
            #[test]
            fn top_level_test() {}
            #[cfg(test)]
            mod tests {
                fn util() {}
                #[tokio::test]
                async fn runs() {}
            }
        "#;
        let units = units_of(src);
        let is_test = |name: &str| unit_named(&units, name).is_test;

        assert_eq!(unit_named(&units, "Greet::hello").kind, UnitKind::Method);
        assert!(units.iter().all(|u| u.symbol_name != "Greet::name"));
        assert_eq!(unit_named(&units, "Foo::run").kind, UnitKind::Method);
        assert_eq!(unit_named(&units, "<Foo as Greet>::name").kind, UnitKind::Method);
        assert!(units.iter().all(|u| u.symbol_name != "Foo::name"));
        assert_eq!(unit_named(&units, "inner::helper").kind, UnitKind::Function);
        assert_eq!(unit_named(&units, "inner::helper::nested").kind, UnitKind::Function);

        assert!(!is_test("Greet::hello"));
        assert!(!is_test("inner::helper"));
        assert!(!is_test("prod_only"));
        assert!(is_test("top_level_test"));
        assert!(is_test("tests::util"));
        assert!(is_test("tests::runs"));
    }

    #[test]
    fn cfg_predicates_detect_test_only_items() {
        let attrs_of = |src: &str| -> Vec<syn::Attribute> {
            let item: syn::ItemFn = syn::parse_str(src).expect("fn parses");
            item.attrs
        };
        assert!(attrs_mark_test(&attrs_of("#[cfg(all(test, unix))] fn f() {}")));
        assert!(attrs_mark_test(&attrs_of("#[cfg(any(test, test))] fn f() {}")));
        assert!(!attrs_mark_test(&attrs_of("#[cfg(any(test, unix))] fn f() {}")));
        assert!(!attrs_mark_test(&attrs_of("#[cfg(not(test))] fn f() {}")));
        assert!(!attrs_mark_test(&attrs_of("#[cfg(feature = \"test\")] fn f() {}")));
    }

    #[test]
    fn extraction_includes_type_shapes() {
        let file = syn::parse_file("struct A { x: u8, y: u8 } enum E { P, Q } trait T { fn t(&self); }")
            .expect("parses");
        let ex = extract_syn_file(&file, 1, 0, usize::MAX);
        assert_eq!(ex.type_shapes.len(), 3);
        assert_eq!(ex.type_decls.len(), 3);
    }

    #[test]
    fn legacy_normalizer_preserves_name_positions() {
        let file: syn::ItemFn =
            syn::parse_str("fn f(a: u8) -> u8 { a.wrapping_add(std::cmp::max(a, 1)); println!(\"x\"); a }")
                .expect("parses");
        let toks = normalize_token_stream(file.to_token_stream()).join(" ");
        assert!(toks.contains(". wrapping_add"), "{toks}");
        assert!(toks.contains("std : : cmp : : max"), "{toks}");
        assert!(toks.contains("println !"), "{toks}");
        assert!(toks.contains("fn $v0 ( $v1 : u8 )"), "{toks}");
    }

    #[test]
    fn lowercase_const_patterns_are_not_fresh_bindings() {
        let one = only_unit("const one: u8 = 1;\nfn f(x: u8) -> u8 { match x { one => 10, _ => 20 } }");
        let two = only_unit("const two: u8 = 2;\nfn f(y: u8) -> u8 { match y { two => 10, _ => 20 } }");
        assert_ne!(one.strict_blake3, two.strict_blake3);
        assert_ne!(one.literal_blake3, two.literal_blake3);
        assert!(one.strict_tokens.join(" ").contains("match $p0 { one = >"), "{:?}", one.strict_tokens);

        // Block-local and enclosing-module consts are visible; statics too.
        let block = only_unit("fn f(x: u8) -> u8 { const one: u8 = 1; match x { one => 10, _ => 20 } }");
        let toks = block.strict_tokens.join(" ");
        assert!(toks.contains("{ one = >"), "{toks}");
        let units = units_of(
            "static lim: u8 = 9;\nmod m { const one: u8 = 1; fn g(x: u8) -> u8 { match x { one => 1, lim => 2, _ => 3 } } }",
        );
        let toks = unit_named(&units, "m::g").strict_tokens.join(" ");
        assert!(toks.contains("one = > LIT:1 , lim = >"), "{toks}");

        // Without a visible const, the same pattern is an ordinary binding...
        let free = only_unit("fn f(x: u8) -> u8 { match x { one => one, } }");
        assert!(free.strict_tokens.join(" ").contains("{ $l0 = > $l0 , }"));
        // ...including when the const lives in a sibling block that has ended.
        let sibling = only_unit("fn f(x: u8) -> u8 { { const one: u8 = 1; } match x { one => one, } }");
        assert!(sibling.strict_tokens.join(" ").contains("{ $l0 = > $l0 , }"));
        // `ref`/`mut`/`@` forms are always bindings (they cannot name a const).
        let by_ref = only_unit("const one: u8 = 1;\nfn f(x: u8) -> u8 { match x { ref one => *one } }");
        assert!(by_ref.strict_tokens.join(" ").contains("ref $l0 = > * $l0"));
    }

    #[test]
    fn ast_parsed_macros_pin_shorthands_matches_guards_and_named_format_args() {
        let left = only_unit("fn a(x: u8, y: u8) -> Vec<Pair> { let a = x; let b = y; vec![Pair { a, b }; 3] }");
        let right = only_unit("fn b(x: u8, y: u8) -> Vec<Pair> { let b = x; let a = y; vec![Pair { b, a }; 3] }");
        assert_ne!(left.strict_blake3, right.strict_blake3);
        assert_ne!(left.literal_blake3, right.literal_blake3);

        let m1 = only_unit("fn a(x: Option<u8>) -> bool { matches!(x, Some(v) if v > 0) }");
        let m2 = only_unit("fn b(y: Option<u8>) -> bool { matches!(y, Some(w) if w > 0) }");
        assert_eq!(m1.strict_blake3, m2.strict_blake3);

        let f1 = only_unit(r#"fn a(p: u8) -> String { let val = 1u8; let x = p; format!("{val}", val = x) }"#);
        let f2 = only_unit(r#"fn b(q: u8) -> String { let tmp = 1u8; let y = q; format!("{val}", val = y) }"#);
        assert_eq!(f1.strict_blake3, f2.strict_blake3);
        assert!(f1.strict_tokens.join(" ").contains("val = $l1"), "{:?}", f1.strict_tokens);
    }
}
