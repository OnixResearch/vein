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

use proc_macro2::{Delimiter, Ident, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::visit::Visit;

use crate::macro_ast::{FormatMacroArg, ParsedMacroBody, parse_known_macro};
use crate::scope::{
    self, ConstScope, ItemPathContext, ItemPathHost, LexicalEnv, LexicalHost,
    collect_block_const_names, collect_const_names, collect_mod_const_names,
};
use crate::types::{TypeShape, extract_type_shapes};

/// Granularity of an extracted code unit.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum UnitKind {
    Function,
    Method,
    File,
    Block,
}

/// API visibility of an extracted code unit.
#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum Visibility {
    #[default]
    Private,
    Restricted,
    Public,
}

pub(crate) fn rust_visibility(vis: &syn::Visibility) -> Visibility {
    match vis {
        syn::Visibility::Public(_) => Visibility::Public,
        syn::Visibility::Restricted(_) => Visibility::Restricted,
        syn::Visibility::Inherited => Visibility::Private,
    }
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
    /// Declared visibility of this unit (`Private` when absent in legacy JSON).
    #[serde(default)]
    pub visibility: Visibility,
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
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern",
    "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub",
    "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true", "type",
    "unsafe", "use", "where", "while",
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
                if s.starts_with('"')
                    || s.starts_with("r\"")
                    || s.starts_with("r#")
                    || s.starts_with("b\"")
                {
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
    i >= 1 && is_punct(tokens.get(i - 1), '.') && !(i >= 2 && is_punct(tokens.get(i - 2), '.'))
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
    /// Bindings by canonical name, beside the visible pattern-resolvable items
    /// (which, unlike bindings, stay visible inside nested items).
    env: LexicalEnv<String>,
    next_param: usize,
    next_local: usize,
    binding_params: bool,
    self_fn: Option<String>,
    rewrites: BTreeMap<SpanKey, Rewrite>,
}

impl Resolver {
    fn new(self_fn: Option<String>, consts: ConstScope) -> Self {
        Self {
            env: LexicalEnv::new(consts),
            self_fn,
            ..Self::default()
        }
    }

    fn lookup(&self, name: &str) -> Option<&String> {
        self.env.scopes.lookup(name)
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

    /// Run `f` in an item context that cannot see enclosing locals and numbers
    /// its own bindings from zero.
    fn isolated(&mut self, f: impl FnOnce(&mut Self)) {
        let scopes = std::mem::take(&mut self.env.scopes);
        let counters = (self.next_param, self.next_local, self.binding_params);
        (self.next_param, self.next_local, self.binding_params) = (0, 0, false);
        f(self);
        self.env.scopes = scopes;
        (self.next_param, self.next_local, self.binding_params) = counters;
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

impl LexicalHost for Resolver {
    type Binding = String;

    fn env(&mut self) -> &mut LexicalEnv<String> {
        &mut self.env
    }

    /// Bind every name introduced by `pat` to a fresh canonical name, recording
    /// its rewrite. Or-pattern alternatives (`A(x) | B(x)`) share one name.
    fn bind_pattern(&mut self, pat: &syn::Pat) {
        let mut pending: BTreeMap<String, String> = BTreeMap::new();
        for binding in self.env.pattern_bindings(pat) {
            let name = binding.ident.to_string();
            let canon = match pending.get(&name) {
                Some(existing) => existing.clone(),
                None => {
                    let canon = self.fresh();
                    pending.insert(name.clone(), canon.clone());
                    canon
                }
            };
            let rewrite = if binding.shorthand {
                Rewrite::Shorthand {
                    field: name,
                    binding: canon,
                }
            } else {
                Rewrite::Replace(canon)
            };
            self.rewrites.insert(span_key(binding.ident), rewrite);
        }
        self.env.scopes.insert_all(pending);
    }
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
        self.with_consts(collect_mod_const_names(node), |r| {
            syn::visit::visit_item_mod(r, node)
        });
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        scope::walk_block(self, node);
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        scope::walk_local(self, node);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        scope::walk_expr_closure(self, node);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        scope::walk_expr_for_loop(self, node);
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        scope::walk_expr_if(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        scope::walk_expr_while(self, node);
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        scope::walk_expr_let(self, node);
    }

    fn visit_expr_match(&mut self, node: &'ast syn::ExprMatch) {
        scope::walk_expr_match(self, node);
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
            self.rewrites
                .insert(span_key(&last.ident), Rewrite::Replace(canon));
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
        let receiver_is_self =
            matches!(&*node.receiver, syn::Expr::Path(p) if p.path.is_ident("self"));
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
// Semantic canonicalization (ASCII lowercase hex predicates + primitive consts)
// ---------------------------------------------------------------------------

/// A primitive literal value declared by an unambiguous, non-`cfg` `const` item.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ConstLiteral {
    /// Canonical Rust expression text (e.g. `"64"`, `"-1"`, `"\"blake3:\""`, `"'a'"`, `"true"`, `"b'a'"`).
    pub(crate) rust_expr: String,
    /// Declared Rust type (e.g. `"&str"`, `"usize"`, `"u8"`, `"char"`, `"bool"`).
    pub(crate) ty: &'static str,
    /// Whether this constant has a numeric integer type (used to skip method-receiver / `&K` inlining).
    pub(crate) is_int: bool,
}

/// Map from identifier name to its unambiguous primitive literal value (`None` = ambiguous,
/// `cfg`-gated, non-primitive, or shadowed by another item in the same scope).
pub(crate) type PrimitiveConstMap = BTreeMap<String, Option<ConstLiteral>>;

/// Lexical stack of [`PrimitiveConstMap`] frames (module + enclosing blocks).
#[derive(Debug, Clone, Default)]
pub(crate) struct PrimitiveConstScope {
    frames: Vec<PrimitiveConstMap>,
}

impl PrimitiveConstScope {
    pub(crate) fn new(root: PrimitiveConstMap) -> Self {
        Self { frames: vec![root] }
    }

    pub(crate) fn push(&mut self, frame: PrimitiveConstMap) {
        self.frames.push(frame);
    }

    pub(crate) fn pop(&mut self) {
        self.frames.pop();
    }

    /// Look up `name` in the innermost frame declaring it; `None` if absent or ambiguous/blocked.
    pub(crate) fn lookup(&self, name: &str) -> Option<&ConstLiteral> {
        for frame in self.frames.iter().rev() {
            if let Some(entry) = frame.get(name) {
                return entry.as_ref();
            }
        }
        None
    }
}

/// Metadata recorded during semantic canonicalization of a function body.
#[derive(Debug, Clone, Default)]
pub(crate) struct CanonicalizeRecord {
    /// Span `(line, col)` of an inlined const expression -> its declared primitive type.
    pub(crate) inlined_const_types: BTreeMap<(usize, usize), &'static str>,
    /// Names of `const` items whose values were inlined into the body.
    pub(crate) inlined_const_names: BTreeSet<String>,
}

fn is_cfg_or_cfg_attr(attr: &syn::Attribute) -> bool {
    attr.path().is_ident("cfg") || attr.path().is_ident("cfg_attr")
}

/// Extract the primitive type name of a `const` item (`&str`, `bool`, `char`, or integer).
fn parse_primitive_const_type(ty: &syn::Type) -> Option<&'static str> {
    match ty {
        syn::Type::Reference(r) => {
            if r.mutability.is_some() {
                return None;
            }
            if let Some(lt) = &r.lifetime
                && lt.ident != "static"
            {
                return None;
            }
            match r.elem.as_ref() {
                syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("str") => {
                    Some("&str")
                }
                _ => None,
            }
        }
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let ident = tp.path.get_ident()?.to_string();
            match ident.as_str() {
                "bool" => Some("bool"),
                "char" => Some("char"),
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
        _ => None,
    }
}

pub(crate) fn is_signed_int_type(ty: &str) -> bool {
    matches!(ty, "i8" | "i16" | "i32" | "i64" | "i128" | "isize")
}

pub(crate) fn is_int_type(ty: &str) -> bool {
    matches!(
        ty,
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
    )
}

pub(crate) fn strip_parens_expr(mut expr: &syn::Expr) -> &syn::Expr {
    loop {
        match expr {
            syn::Expr::Paren(p) if p.attrs.is_empty() => expr = &p.expr,
            syn::Expr::Group(g) if g.attrs.is_empty() => expr = &g.expr,
            _ => return expr,
        }
    }
}

fn parse_const_literal(ty: &syn::Type, expr: &syn::Expr) -> Option<ConstLiteral> {
    let prim_ty = parse_primitive_const_type(ty)?;
    let expr = strip_parens_expr(expr);
    if let syn::Expr::Unary(u) = expr
        && u.attrs.is_empty()
        && matches!(u.op, syn::UnOp::Neg(_))
        && is_signed_int_type(prim_ty)
        && let syn::Expr::Lit(el) = strip_parens_expr(&u.expr)
        && el.attrs.is_empty()
        && let syn::Lit::Int(li) = &el.lit
    {
        let suffix = li.suffix();
        if !suffix.is_empty() && suffix != prim_ty {
            return None;
        }
        let val = li.base10_parse::<u128>().ok()?;
        let neg_expr = format!("-{val}");
        return Some(ConstLiteral {
            rust_expr: neg_expr,
            ty: prim_ty,
            is_int: true,
        });
    }
    let syn::Expr::Lit(el) = expr else {
        return None;
    };
    if !el.attrs.is_empty() {
        return None;
    }
    match (&el.lit, prim_ty) {
        (syn::Lit::Str(ls), "&str") => {
            let rendered = proc_macro2::Literal::string(&ls.value()).to_string();
            Some(ConstLiteral {
                rust_expr: rendered,
                ty: "&str",
                is_int: false,
            })
        }
        (syn::Lit::Char(lc), "char") => {
            let rendered = proc_macro2::Literal::character(lc.value()).to_string();
            Some(ConstLiteral {
                rust_expr: rendered,
                ty: "char",
                is_int: false,
            })
        }
        (syn::Lit::Bool(lb), "bool") => Some(ConstLiteral {
            rust_expr: if lb.value { "true" } else { "false" }.to_owned(),
            ty: "bool",
            is_int: false,
        }),
        (syn::Lit::Byte(lb), "u8") => {
            let rendered = proc_macro2::Literal::byte_character(lb.value()).to_string();
            Some(ConstLiteral {
                rust_expr: rendered,
                ty: "u8",
                is_int: false,
            })
        }
        (syn::Lit::Int(li), ty_name) if is_int_type(ty_name) => {
            let suffix = li.suffix();
            if !suffix.is_empty() && suffix != ty_name {
                return None;
            }
            let val = li.base10_parse::<u128>().ok()?;
            Some(ConstLiteral {
                rust_expr: val.to_string(),
                ty: ty_name,
                is_int: true,
            })
        }
        _ => None,
    }
}

fn collect_use_bound_names(tree: &syn::UseTree, out: &mut Vec<String>) {
    match tree {
        syn::UseTree::Path(p) => collect_use_bound_names(&p.tree, out),
        syn::UseTree::Name(n) => {
            let s = n.ident.to_string();
            if s != "self" {
                out.push(s);
            }
        }
        syn::UseTree::Rename(r) => {
            let s = r.rename.to_string();
            if s != "_" {
                out.push(s);
            }
        }
        syn::UseTree::Group(g) => {
            for item in &g.items {
                collect_use_bound_names(item, out);
            }
        }
        syn::UseTree::Glob(_) => {}
    }
}

const MAX_CONST_EVAL_DEPTH: usize = 32;
const MAX_CONST_FIXPOINT_PASSES: usize = 3;

fn int_type_bounds(ty: &str) -> Option<(i128, i128)> {
    match ty {
        "u8" => Some((0, i128::from(u8::MAX))),
        "u16" => Some((0, i128::from(u16::MAX))),
        "u32" => Some((0, i128::from(u32::MAX))),
        "u64" | "usize" => Some((0, i128::from(u64::MAX))),
        "u128" => Some((0, i128::MAX)),
        "i8" => Some((i128::from(i8::MIN), i128::from(i8::MAX))),
        "i16" => Some((i128::from(i16::MIN), i128::from(i16::MAX))),
        "i32" => Some((i128::from(i32::MIN), i128::from(i32::MAX))),
        "i64" | "isize" => Some((i128::from(i64::MIN), i128::from(i64::MAX))),
        "i128" => Some((i128::MIN, i128::MAX)),
        _ => None,
    }
}

/// Pure, checked-arithmetic evaluator for compile-time integer constant expressions.
///
/// Supports integer literals, unary `-`, parenthesized expressions, checked integer casts
/// (`as usize`, `as u64`, `as u32`, etc.), checked binary arithmetic (`+`, `-`, `*`, `/`, `%`,
/// `<<`, `>>` with bounded shift `< 64`), previously collected local `const` identifiers, and
/// well-known digest-length constant paths (`blake3::OUT_LEN`, `sha2::Sha256::OUTPUT_SIZE`).
/// Strictly fail-closed on overflow, division by zero, out-of-range shifts/casts, or unknown paths.
pub(crate) fn eval_const_int_expr(expr: &syn::Expr, env: &PrimitiveConstMap) -> Option<i128> {
    eval_const_int_expr_inner(expr, env, 0)
}

fn eval_const_int_expr_inner(
    expr: &syn::Expr,
    env: &PrimitiveConstMap,
    depth: usize,
) -> Option<i128> {
    if depth >= MAX_CONST_EVAL_DEPTH {
        return None;
    }
    match strip_parens_expr(expr) {
        syn::Expr::Lit(el) if el.attrs.is_empty() => {
            let syn::Lit::Int(li) = &el.lit else {
                return None;
            };
            let suffix = li.suffix();
            if !suffix.is_empty() && !is_int_type(suffix) {
                return None;
            }
            let val = li.base10_parse::<i128>().ok()?;
            if !suffix.is_empty() {
                let (lo, hi) = int_type_bounds(suffix)?;
                if val < lo || val > hi {
                    return None;
                }
            }
            Some(val)
        }
        syn::Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Neg(_)) => {
            eval_const_int_expr_inner(&u.expr, env, depth + 1)?.checked_neg()
        }
        syn::Expr::Cast(ec) if ec.attrs.is_empty() => {
            let cast_ty = parse_primitive_const_type(&ec.ty)?;
            if !is_int_type(cast_ty) {
                return None;
            }
            let (lo, hi) = int_type_bounds(cast_ty)?;
            let val = eval_const_int_expr_inner(&ec.expr, env, depth + 1)?;
            if val < lo || val > hi {
                return None;
            }
            Some(val)
        }
        syn::Expr::Binary(eb) if eb.attrs.is_empty() => {
            let lhs = eval_const_int_expr_inner(&eb.left, env, depth + 1)?;
            let rhs = eval_const_int_expr_inner(&eb.right, env, depth + 1)?;
            match eb.op {
                syn::BinOp::Add(_) => lhs.checked_add(rhs),
                syn::BinOp::Sub(_) => lhs.checked_sub(rhs),
                syn::BinOp::Mul(_) => lhs.checked_mul(rhs),
                syn::BinOp::Div(_) => {
                    if rhs == 0 {
                        None
                    } else {
                        lhs.checked_div(rhs)
                    }
                }
                syn::BinOp::Rem(_) => {
                    if rhs == 0 {
                        None
                    } else {
                        lhs.checked_rem(rhs)
                    }
                }
                syn::BinOp::Shl(_) => {
                    if !(0..64).contains(&rhs) {
                        return None;
                    }
                    let shift = u32::try_from(rhs).ok()?;
                    let factor = 1i128.checked_shl(shift)?;
                    lhs.checked_mul(factor)
                }
                syn::BinOp::Shr(_) => {
                    if !(0..64).contains(&rhs) {
                        return None;
                    }
                    let shift = u32::try_from(rhs).ok()?;
                    lhs.checked_shr(shift)
                }
                _ => None,
            }
        }
        syn::Expr::Path(ep) if ep.attrs.is_empty() && ep.qself.is_none() => {
            if !ep
                .path
                .segments
                .iter()
                .all(|seg| matches!(seg.arguments, syn::PathArguments::None))
            {
                return None;
            }
            let segs: Vec<String> = ep
                .path
                .segments
                .iter()
                .map(|seg| seg.ident.to_string())
                .collect();
            if ep.path.leading_colon.is_none() && segs.len() == 1 {
                let lit = env.get(&segs[0])?.as_ref()?;
                if !lit.is_int {
                    return None;
                }
                return lit.rust_expr.parse::<i128>().ok();
            }
            let seg_refs: Vec<&str> = segs.iter().map(String::as_str).collect();
            match seg_refs.as_slice() {
                ["blake3", "OUT_LEN"] | ["sha2", "Sha256", "OUTPUT_SIZE"] => Some(32),
                _ => None,
            }
        }
        _ => None,
    }
}

fn parse_const_literal_with_env(
    ty: &syn::Type,
    expr: &syn::Expr,
    env: &PrimitiveConstMap,
) -> Option<ConstLiteral> {
    if let Some(lit) = parse_const_literal(ty, expr) {
        return Some(lit);
    }
    let prim_ty = parse_primitive_const_type(ty)?;
    if !is_int_type(prim_ty) {
        return None;
    }
    let val = eval_const_int_expr(expr, env)?;
    let (lo, hi) = int_type_bounds(prim_ty)?;
    if val < lo || val > hi {
        return None;
    }
    Some(ConstLiteral {
        rust_expr: val.to_string(),
        ty: prim_ty,
        is_int: true,
    })
}

/// Collect unambiguous, non-`cfg`-gated primitive `const` definitions from `items`.
/// Duplicate names, `cfg`-gated items, and non-const items occupying the same name are
/// recorded as `None` so they block any outer scope's constant of the same name.
pub(crate) fn collect_primitive_consts<'a>(
    items: impl IntoIterator<Item = &'a syn::Item>,
) -> PrimitiveConstMap {
    let mut map: PrimitiveConstMap = BTreeMap::new();
    let mut blocked: BTreeSet<String> = BTreeSet::new();
    let mut const_items: Vec<(String, &'a syn::ItemConst)> = Vec::new();

    for item in items {
        match item {
            syn::Item::Const(c) => {
                let name = c.ident.to_string();
                if name == "_" {
                    continue;
                }
                if map.contains_key(&name) || c.attrs.iter().any(is_cfg_or_cfg_attr) {
                    blocked.insert(name.clone());
                    map.insert(name, None);
                } else {
                    map.insert(name.clone(), None);
                    const_items.push((name, c));
                }
            }
            syn::Item::Static(s) => {
                let name = s.ident.to_string();
                blocked.insert(name.clone());
                map.insert(name, None);
            }
            syn::Item::Fn(f) => {
                let name = f.sig.ident.to_string();
                blocked.insert(name.clone());
                map.insert(name, None);
            }
            syn::Item::Struct(s) if !matches!(s.fields, syn::Fields::Named(_)) => {
                let name = s.ident.to_string();
                blocked.insert(name.clone());
                map.insert(name, None);
            }
            syn::Item::Use(u) => {
                let mut names = Vec::new();
                collect_use_bound_names(&u.tree, &mut names);
                for n in names {
                    blocked.insert(n.clone());
                    map.insert(n, None);
                }
            }
            _ => {}
        }
    }

    const_items.retain(|(name, _)| !blocked.contains(name));

    for _ in 0..MAX_CONST_FIXPOINT_PASSES {
        let mut progressed = false;
        for (name, c) in &const_items {
            if map.get(name).and_then(Option::as_ref).is_some() {
                continue;
            }
            if let Some(lit) = parse_const_literal_with_env(&c.ty, &c.expr, &map) {
                map.insert(name.clone(), Some(lit));
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }

    map
}

fn collect_block_primitive_consts(stmts: &[syn::Stmt]) -> PrimitiveConstMap {
    collect_primitive_consts(stmts.iter().filter_map(|s| match s {
        syn::Stmt::Item(item) => Some(item),
        _ => None,
    }))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HexDomain {
    Byte,
    Char,
    Either,
}

fn hex_domains_compatible(a: HexDomain, b: HexDomain) -> bool {
    a == b || a == HexDomain::Either || b == HexDomain::Either
}

enum HexAtom {
    Digit(HexDomain, Ident),
    LowerAlphaHex(HexDomain, Ident),
    FullLowerHex(Ident),
    AsciiHexDigit(Ident),
    NotAsciiUppercase(Ident),
}

fn bare_ident_of(expr: &syn::Expr) -> Option<Ident> {
    let syn::Expr::Path(ep) = strip_parens_expr(expr) else {
        return None;
    };
    if !ep.attrs.is_empty()
        || ep.qself.is_some()
        || ep.path.leading_colon.is_some()
        || ep.path.segments.len() != 1
    {
        return None;
    }
    let seg = &ep.path.segments[0];
    if !matches!(seg.arguments, syn::PathArguments::None) {
        return None;
    }
    let name = seg.ident.to_string();
    if matches!(name.as_str(), "true" | "false" | "self" | "Self") {
        return None;
    }
    Some(seg.ident.clone())
}

/// Extract the pure, side-effect-free subject identifier (`b` or `*b`).
fn pure_subject_ident(expr: &syn::Expr) -> Option<Ident> {
    let expr = strip_parens_expr(expr);
    if let Some(id) = bare_ident_of(expr) {
        return Some(id);
    }
    if let syn::Expr::Unary(u) = expr
        && u.attrs.is_empty()
        && matches!(u.op, syn::UnOp::Deref(_))
    {
        return bare_ident_of(&u.expr);
    }
    None
}

/// Extract the subject identifier from `.contains(&b)`, `.contains(&*b)`, or `.contains(b)`.
fn contains_arg_subject(expr: &syn::Expr) -> Option<Ident> {
    let expr = strip_parens_expr(expr);
    if let syn::Expr::Reference(r) = expr
        && r.attrs.is_empty()
        && r.mutability.is_none()
    {
        return pure_subject_ident(&r.expr);
    }
    pure_subject_ident(expr)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CharOrByteLit {
    Byte(u8),
    Char(char),
}

fn char_or_byte_lit(expr: &syn::Expr) -> Option<CharOrByteLit> {
    let syn::Expr::Lit(el) = strip_parens_expr(expr) else {
        return None;
    };
    if !el.attrs.is_empty() {
        return None;
    }
    match &el.lit {
        syn::Lit::Byte(lb) => Some(CharOrByteLit::Byte(lb.value())),
        syn::Lit::Char(lc) => Some(CharOrByteLit::Char(lc.value())),
        _ => None,
    }
}

/// Classify a closed/half-open literal range expression `(lo..=hi)` or `(lo..hi)` into
/// digit (`0..=9`) or lowercase hex alpha (`a..=f`).
fn classify_literal_range_expr(expr: &syn::Expr) -> Option<(HexDomain, bool)> {
    let syn::Expr::Range(r) = strip_parens_expr(expr) else {
        return None;
    };
    if !r.attrs.is_empty() {
        return None;
    }
    let start = char_or_byte_lit(r.start.as_deref()?)?;
    let end = char_or_byte_lit(r.end.as_deref()?)?;
    let closed = matches!(r.limits, syn::RangeLimits::Closed(_));
    match (start, end, closed) {
        (CharOrByteLit::Byte(b'0'), CharOrByteLit::Byte(b'9'), true)
        | (CharOrByteLit::Byte(b'0'), CharOrByteLit::Byte(b':'), false) => {
            Some((HexDomain::Byte, true))
        }
        (CharOrByteLit::Byte(b'a'), CharOrByteLit::Byte(b'f'), true)
        | (CharOrByteLit::Byte(b'a'), CharOrByteLit::Byte(b'g'), false) => {
            Some((HexDomain::Byte, false))
        }
        (CharOrByteLit::Char('0'), CharOrByteLit::Char('9'), true)
        | (CharOrByteLit::Char('0'), CharOrByteLit::Char(':'), false) => {
            Some((HexDomain::Char, true))
        }
        (CharOrByteLit::Char('a'), CharOrByteLit::Char('f'), true)
        | (CharOrByteLit::Char('a'), CharOrByteLit::Char('g'), false) => {
            Some((HexDomain::Char, false))
        }
        _ => None,
    }
}

/// Collect exact byte or char codepoints covered by a literal/range/or pattern.
enum PatCharSet {
    Bytes(BTreeSet<u8>),
    Chars(BTreeSet<char>),
}

fn collect_pat_charset(pat: &syn::Pat) -> Option<PatCharSet> {
    fn visit(pat: &syn::Pat, acc: &mut Option<PatCharSet>) -> bool {
        match pat {
            syn::Pat::Paren(p) if p.attrs.is_empty() => visit(&p.pat, acc),
            syn::Pat::Or(o) if o.attrs.is_empty() => o.cases.iter().all(|c| visit(c, acc)),
            syn::Pat::Lit(pl) if pl.attrs.is_empty() => {
                let lit = match &pl.lit {
                    syn::Lit::Byte(b) => CharOrByteLit::Byte(b.value()),
                    syn::Lit::Char(c) => CharOrByteLit::Char(c.value()),
                    _ => return false,
                };
                insert_lit(acc, lit)
            }
            syn::Pat::Range(pr) if pr.attrs.is_empty() => {
                let (Some(start), Some(end)) = (
                    pr.start.as_deref().and_then(char_or_byte_lit),
                    pr.end.as_deref().and_then(char_or_byte_lit),
                ) else {
                    return false;
                };
                let closed = matches!(pr.limits, syn::RangeLimits::Closed(_));
                match (start, end) {
                    (CharOrByteLit::Byte(lo), CharOrByteLit::Byte(hi)) => {
                        let Some(end_incl) = (if closed { Some(hi) } else { hi.checked_sub(1) })
                        else {
                            return false;
                        };
                        if lo > end_incl {
                            return false;
                        }
                        for b in lo..=end_incl {
                            if !insert_lit(acc, CharOrByteLit::Byte(b)) {
                                return false;
                            }
                        }
                        true
                    }
                    (CharOrByteLit::Char(lo), CharOrByteLit::Char(hi)) => {
                        let lo_u = u32::from(lo);
                        let Some(hi_u) = (if closed {
                            Some(u32::from(hi))
                        } else {
                            u32::from(hi).checked_sub(1)
                        }) else {
                            return false;
                        };
                        if lo_u > hi_u || hi_u - lo_u > 128 {
                            return false;
                        }
                        for code in lo_u..=hi_u {
                            let Some(ch) = char::from_u32(code) else {
                                return false;
                            };
                            if !insert_lit(acc, CharOrByteLit::Char(ch)) {
                                return false;
                            }
                        }
                        true
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
    fn insert_lit(acc: &mut Option<PatCharSet>, lit: CharOrByteLit) -> bool {
        match (acc.as_mut(), lit) {
            (None, CharOrByteLit::Byte(b)) => {
                *acc = Some(PatCharSet::Bytes(BTreeSet::from([b])));
                true
            }
            (None, CharOrByteLit::Char(c)) => {
                *acc = Some(PatCharSet::Chars(BTreeSet::from([c])));
                true
            }
            (Some(PatCharSet::Bytes(set)), CharOrByteLit::Byte(b)) => {
                set.insert(b);
                true
            }
            (Some(PatCharSet::Chars(set)), CharOrByteLit::Char(c)) => {
                set.insert(c);
                true
            }
            _ => false,
        }
    }
    let mut acc = None;
    if visit(pat, &mut acc) { acc } else { None }
}

fn classify_pat_hex(pat: &syn::Pat, subj: Ident) -> Option<HexAtom> {
    let set = collect_pat_charset(pat)?;
    match set {
        PatCharSet::Bytes(bs) => {
            let digits: BTreeSet<u8> = (b'0'..=b'9').collect();
            let alpha: BTreeSet<u8> = (b'a'..=b'f').collect();
            let full: BTreeSet<u8> = digits.union(&alpha).copied().collect();
            if bs == full {
                Some(HexAtom::FullLowerHex(subj))
            } else if bs == digits {
                Some(HexAtom::Digit(HexDomain::Byte, subj))
            } else if bs == alpha {
                Some(HexAtom::LowerAlphaHex(HexDomain::Byte, subj))
            } else {
                None
            }
        }
        PatCharSet::Chars(cs) => {
            let digits: BTreeSet<char> = ('0'..='9').collect();
            let alpha: BTreeSet<char> = ('a'..='f').collect();
            let full: BTreeSet<char> = digits.union(&alpha).copied().collect();
            if cs == full {
                Some(HexAtom::FullLowerHex(subj))
            } else if cs == digits {
                Some(HexAtom::Digit(HexDomain::Char, subj))
            } else if cs == alpha {
                Some(HexAtom::LowerAlphaHex(HexDomain::Char, subj))
            } else {
                None
            }
        }
    }
}

/// Extract a `(subj, is_lower_bound, lit)` comparison from `x >= lo` / `lo <= x` / `x <= hi` / `hi >= x`.
fn parse_inclusive_bound(expr: &syn::Expr) -> Option<(Ident, bool, CharOrByteLit)> {
    let syn::Expr::Binary(b) = strip_parens_expr(expr) else {
        return None;
    };
    if !b.attrs.is_empty() {
        return None;
    }
    match b.op {
        syn::BinOp::Ge(_) => {
            if let (Some(id), Some(lit)) = (pure_subject_ident(&b.left), char_or_byte_lit(&b.right))
            {
                Some((id, true, lit))
            } else if let (Some(lit), Some(id)) =
                (char_or_byte_lit(&b.left), pure_subject_ident(&b.right))
            {
                Some((id, false, lit))
            } else {
                None
            }
        }
        syn::BinOp::Le(_) => {
            if let (Some(id), Some(lit)) = (pure_subject_ident(&b.left), char_or_byte_lit(&b.right))
            {
                Some((id, false, lit))
            } else if let (Some(lit), Some(id)) =
                (char_or_byte_lit(&b.left), pure_subject_ident(&b.right))
            {
                Some((id, true, lit))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn classify_hex_atom(expr: &syn::Expr) -> Option<HexAtom> {
    let expr = strip_parens_expr(expr);
    match expr {
        syn::Expr::MethodCall(mc) if mc.attrs.is_empty() && mc.turbofish.is_none() => {
            let method = mc.method.to_string();
            if mc.args.is_empty() {
                let subj = pure_subject_ident(&mc.receiver)?;
                match method.as_str() {
                    "is_ascii_digit" => Some(HexAtom::Digit(HexDomain::Either, subj)),
                    "is_ascii_hexdigit" => Some(HexAtom::AsciiHexDigit(subj)),
                    _ => None,
                }
            } else if method == "contains" && mc.args.len() == 1 {
                let (dom, is_digit) = classify_literal_range_expr(&mc.receiver)?;
                let subj = contains_arg_subject(&mc.args[0])?;
                if is_digit {
                    Some(HexAtom::Digit(dom, subj))
                } else {
                    Some(HexAtom::LowerAlphaHex(dom, subj))
                }
            } else {
                None
            }
        }
        syn::Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Not(_)) => {
            let syn::Expr::MethodCall(mc) = strip_parens_expr(&u.expr) else {
                return None;
            };
            if mc.attrs.is_empty()
                && mc.turbofish.is_none()
                && mc.args.is_empty()
                && mc.method == "is_ascii_uppercase"
            {
                let subj = pure_subject_ident(&mc.receiver)?;
                Some(HexAtom::NotAsciiUppercase(subj))
            } else {
                None
            }
        }
        syn::Expr::Macro(em) if em.attrs.is_empty() => {
            let Some(Ok(ParsedMacroBody::Matches {
                expr: scrutinee,
                pat,
                guard: None,
            })) = parse_known_macro(&em.mac)
            else {
                return None;
            };
            let subj = pure_subject_ident(&scrutinee)?;
            classify_pat_hex(&pat, subj)
        }
        syn::Expr::Binary(b) if b.attrs.is_empty() && matches!(b.op, syn::BinOp::And(_)) => {
            let (id1, lo1, lit1) = parse_inclusive_bound(&b.left)?;
            let (id2, lo2, lit2) = parse_inclusive_bound(&b.right)?;
            if id1 != id2 || lo1 == lo2 {
                return None;
            }
            let (lo_lit, hi_lit) = if lo1 { (lit1, lit2) } else { (lit2, lit1) };
            match (lo_lit, hi_lit) {
                (CharOrByteLit::Byte(b'0'), CharOrByteLit::Byte(b'9')) => {
                    Some(HexAtom::Digit(HexDomain::Byte, id1))
                }
                (CharOrByteLit::Byte(b'a'), CharOrByteLit::Byte(b'f')) => {
                    Some(HexAtom::LowerAlphaHex(HexDomain::Byte, id1))
                }
                (CharOrByteLit::Char('0'), CharOrByteLit::Char('9')) => {
                    Some(HexAtom::Digit(HexDomain::Char, id1))
                }
                (CharOrByteLit::Char('a'), CharOrByteLit::Char('f')) => {
                    Some(HexAtom::LowerAlphaHex(HexDomain::Char, id1))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn expr_is_bool_lit(expr: &syn::Expr, expected: bool) -> bool {
    matches!(
        strip_parens_expr(expr),
        syn::Expr::Lit(el) if el.attrs.is_empty() && matches!(&el.lit, syn::Lit::Bool(lb) if lb.value == expected)
    )
}

/// If `expr` is a pure Rust ASCII lowercase hex predicate on a pure subject `b` (or `*b`),
/// return the subject's `Ident` (preserving its original source span).
fn match_ascii_lower_hex_pred(expr: &syn::Expr) -> Option<Ident> {
    let expr = strip_parens_expr(expr);
    if let Some(HexAtom::FullLowerHex(id)) = classify_hex_atom(expr) {
        return Some(id);
    }
    match expr {
        syn::Expr::Binary(b) if b.attrs.is_empty() => match b.op {
            syn::BinOp::Or(_) => {
                let left = classify_hex_atom(&b.left)?;
                let right = classify_hex_atom(&b.right)?;
                match (left, right) {
                    (HexAtom::Digit(d1, id1), HexAtom::LowerAlphaHex(d2, id2))
                    | (HexAtom::LowerAlphaHex(d1, id1), HexAtom::Digit(d2, id2))
                        if id1 == id2 && hex_domains_compatible(d1, d2) =>
                    {
                        Some(id1)
                    }
                    _ => None,
                }
            }
            syn::BinOp::And(_) => {
                let left = classify_hex_atom(&b.left)?;
                let right = classify_hex_atom(&b.right)?;
                match (left, right) {
                    (HexAtom::AsciiHexDigit(id1), HexAtom::NotAsciiUppercase(id2))
                    | (HexAtom::NotAsciiUppercase(id1), HexAtom::AsciiHexDigit(id2))
                        if id1 == id2 =>
                    {
                        Some(id1)
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        syn::Expr::Match(m) if m.attrs.is_empty() && m.arms.len() == 2 => {
            let subj = pure_subject_ident(&m.expr)?;
            let arm0 = &m.arms[0];
            let arm1 = &m.arms[1];
            if arm0.attrs.is_empty()
                && arm1.attrs.is_empty()
                && arm0.guard.is_none()
                && arm1.guard.is_none()
                && matches!(arm1.pat, syn::Pat::Wild(_))
                && expr_is_bool_lit(&arm0.body, true)
                && expr_is_bool_lit(&arm1.body, false)
                && matches!(
                    classify_pat_hex(&arm0.pat, subj.clone()),
                    Some(HexAtom::FullLowerHex(_))
                )
            {
                Some(subj)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Build the canonical synthetic call `::__vein_sem::is_ascii_lower_hex(<subject>)`.
/// The synthetic path uses `Span::call_site()` (never colliding with parsed spans), while
/// `<subject>` retains its exact original span so scope resolvers rename it normally.
fn build_canon_hex_call(subject: Ident) -> syn::Expr {
    let call_span = Span::call_site();
    let mut path_segments = Punctuated::new();
    path_segments.push(syn::PathSegment::from(Ident::new("__vein_sem", call_span)));
    path_segments.push(syn::PathSegment::from(Ident::new(
        "is_ascii_lower_hex",
        call_span,
    )));
    let func_expr = syn::Expr::Path(syn::ExprPath {
        attrs: Vec::new(),
        qself: None,
        path: syn::Path {
            leading_colon: Some(syn::Token![::](call_span)),
            segments: path_segments,
        },
    });
    let mut arg_segments = Punctuated::new();
    arg_segments.push(syn::PathSegment::from(subject));
    let arg_expr = syn::Expr::Path(syn::ExprPath {
        attrs: Vec::new(),
        qself: None,
        path: syn::Path {
            leading_colon: None,
            segments: arg_segments,
        },
    });
    let mut args = Punctuated::new();
    args.push(arg_expr);
    syn::Expr::Call(syn::ExprCall {
        attrs: Vec::new(),
        func: Box::new(func_expr),
        paren_token: syn::token::Paren(call_span),
        args,
    })
}

/// Build a literal expression representing `lit` whose literal token carries `orig_span`.
fn build_const_literal_expr(lit: &ConstLiteral, orig_span: Span) -> Option<syn::Expr> {
    let mut expr: syn::Expr = syn::parse_str(&lit.rust_expr).ok()?;
    fn set_lit_span(expr: &mut syn::Expr, span: Span) {
        match expr {
            syn::Expr::Lit(el) => el.lit.set_span(span),
            syn::Expr::Unary(u) => set_lit_span(&mut u.expr, span),
            _ => {}
        }
    }
    set_lit_span(&mut expr, orig_span);
    Some(expr)
}

struct SemanticCanonicalizer<'c> {
    const_scope: PrimitiveConstScope,
    pattern_consts: ConstScope,
    bindings: Vec<BTreeSet<String>>,
    record: CanonicalizeRecord,
    _marker: std::marker::PhantomData<&'c ()>,
}

impl SemanticCanonicalizer<'_> {
    fn new(const_scope: PrimitiveConstScope, pattern_consts: ConstScope) -> Self {
        Self {
            const_scope,
            pattern_consts,
            bindings: Vec::new(),
            record: CanonicalizeRecord::default(),
            _marker: std::marker::PhantomData,
        }
    }

    fn push_scope(&mut self) {
        self.bindings.push(BTreeSet::new());
    }

    fn pop_scope(&mut self) {
        self.bindings.pop();
    }

    fn is_bound(&self, name: &str) -> bool {
        self.bindings.iter().rev().any(|frame| frame.contains(name))
    }

    fn bind_pat(&mut self, pat: &syn::Pat, irrefutable: bool) {
        let mut bound = Vec::new();
        let names_const = |name: &str| !self.is_bound(name) && self.pattern_consts.contains(name);
        scope::collect_pattern_bindings(pat, &names_const, &mut bound);
        let mut extra_shadows = BTreeSet::new();
        collect_shadowing_pat_idents(pat, irrefutable, &mut extra_shadows);
        if let Some(frame) = self.bindings.last_mut() {
            for b in bound {
                frame.insert(b.ident.to_string());
            }
            frame.extend(extra_shadows);
        }
    }

    fn is_unshadowed_int_const_path(&self, expr: &syn::Expr) -> bool {
        let Some(id) = bare_ident_of(expr) else {
            return false;
        };
        let name = id.to_string();
        !self.is_bound(&name) && self.const_scope.lookup(&name).is_some_and(|lit| lit.is_int)
    }

    fn canonicalize_block(&mut self, block: &mut syn::Block) {
        let block_consts = collect_block_primitive_consts(&block.stmts);
        let block_pat_consts = collect_block_const_names(&block.stmts);
        self.const_scope.push(block_consts);
        self.pattern_consts.push(block_pat_consts);
        self.push_scope();
        for stmt in &mut block.stmts {
            self.canonicalize_stmt(stmt);
        }
        self.pop_scope();
        self.pattern_consts.pop();
        self.const_scope.pop();
    }

    fn canonicalize_stmt(&mut self, stmt: &mut syn::Stmt) {
        match stmt {
            syn::Stmt::Local(local) => {
                if let Some(init) = &mut local.init {
                    self.canonicalize_expr(&mut init.expr);
                    if let Some((_, diverge)) = &mut init.diverge {
                        self.canonicalize_expr(diverge);
                    }
                }
                self.bind_pat(
                    &local.pat,
                    local.init.as_ref().is_none_or(|i| i.diverge.is_none()),
                );
            }
            syn::Stmt::Expr(expr, _) => self.canonicalize_expr(expr),
            syn::Stmt::Item(_) | syn::Stmt::Macro(_) => {}
        }
    }

    fn canonicalize_expr(&mut self, expr: &mut syn::Expr) {
        match expr {
            syn::Expr::Block(b) => self.canonicalize_block(&mut b.block),
            syn::Expr::Unsafe(u) => self.canonicalize_block(&mut u.block),
            syn::Expr::Async(a) => self.canonicalize_block(&mut a.block),
            syn::Expr::Const(c) => self.canonicalize_block(&mut c.block),
            syn::Expr::Loop(l) => self.canonicalize_block(&mut l.body),
            syn::Expr::TryBlock(t) => self.canonicalize_block(&mut t.block),
            syn::Expr::If(i) => {
                self.push_scope();
                self.canonicalize_expr(&mut i.cond);
                self.canonicalize_block(&mut i.then_branch);
                self.pop_scope();
                if let Some((_, eb)) = &mut i.else_branch {
                    self.canonicalize_expr(eb);
                }
            }
            syn::Expr::While(w) => {
                self.push_scope();
                self.canonicalize_expr(&mut w.cond);
                self.canonicalize_block(&mut w.body);
                self.pop_scope();
            }
            syn::Expr::ForLoop(f) => {
                self.canonicalize_expr(&mut f.expr);
                self.push_scope();
                self.bind_pat(&f.pat, true);
                self.canonicalize_block(&mut f.body);
                self.pop_scope();
            }
            syn::Expr::Closure(c) => {
                self.push_scope();
                for input in &c.inputs {
                    self.bind_pat(input, true);
                }
                self.canonicalize_expr(&mut c.body);
                self.pop_scope();
            }
            syn::Expr::Let(l) => {
                self.canonicalize_expr(&mut l.expr);
                self.bind_pat(&l.pat, false);
            }
            syn::Expr::Match(m) => {
                self.canonicalize_expr(&mut m.expr);
                for arm in &mut m.arms {
                    self.push_scope();
                    self.bind_pat(&arm.pat, false);
                    if let Some((_, guard)) = &mut arm.guard {
                        self.canonicalize_expr(guard);
                    }
                    self.canonicalize_expr(&mut arm.body);
                    self.pop_scope();
                }
            }
            syn::Expr::Binary(b) => {
                self.canonicalize_expr(&mut b.left);
                self.canonicalize_expr(&mut b.right);
            }
            syn::Expr::Unary(u) => self.canonicalize_expr(&mut u.expr),
            syn::Expr::Call(c) => {
                self.canonicalize_expr(&mut c.func);
                for arg in &mut c.args {
                    self.canonicalize_expr(arg);
                }
            }
            syn::Expr::MethodCall(mc) => {
                if !self.is_unshadowed_int_const_path(&mc.receiver) {
                    self.canonicalize_expr(&mut mc.receiver);
                }
                for arg in &mut mc.args {
                    self.canonicalize_expr(arg);
                }
            }
            syn::Expr::Reference(r) => {
                if !self.is_unshadowed_int_const_path(&r.expr) {
                    self.canonicalize_expr(&mut r.expr);
                }
            }
            syn::Expr::Paren(p) => self.canonicalize_expr(&mut p.expr),
            syn::Expr::Group(g) => self.canonicalize_expr(&mut g.expr),
            syn::Expr::Cast(c) => self.canonicalize_expr(&mut c.expr),
            syn::Expr::Try(t) => self.canonicalize_expr(&mut t.expr),
            syn::Expr::Await(a) => self.canonicalize_expr(&mut a.base),
            syn::Expr::Field(f) => self.canonicalize_expr(&mut f.base),
            syn::Expr::Index(i) => {
                self.canonicalize_expr(&mut i.expr);
                self.canonicalize_expr(&mut i.index);
            }
            syn::Expr::Range(r) => {
                if let Some(start) = &mut r.start {
                    self.canonicalize_expr(start);
                }
                if let Some(end) = &mut r.end {
                    self.canonicalize_expr(end);
                }
            }
            syn::Expr::Tuple(t) => {
                for elem in &mut t.elems {
                    self.canonicalize_expr(elem);
                }
            }
            syn::Expr::Array(a) => {
                for elem in &mut a.elems {
                    self.canonicalize_expr(elem);
                }
            }
            syn::Expr::Repeat(r) => {
                self.canonicalize_expr(&mut r.expr);
                self.canonicalize_expr(&mut r.len);
            }
            syn::Expr::Return(r) => {
                if let Some(e) = &mut r.expr {
                    self.canonicalize_expr(e);
                }
            }
            syn::Expr::Break(b) => {
                if let Some(e) = &mut b.expr {
                    self.canonicalize_expr(e);
                }
            }
            syn::Expr::Assign(a) => {
                self.canonicalize_expr(&mut a.right);
            }
            syn::Expr::Struct(s) => {
                for f in &mut s.fields {
                    if f.colon_token.is_some() {
                        self.canonicalize_expr(&mut f.expr);
                    }
                }
                if let Some(rest) = &mut s.rest {
                    self.canonicalize_expr(rest);
                }
            }
            syn::Expr::Path(ep) => {
                if ep.attrs.is_empty()
                    && ep.qself.is_none()
                    && ep.path.leading_colon.is_none()
                    && ep.path.segments.len() == 1
                    && matches!(ep.path.segments[0].arguments, syn::PathArguments::None)
                {
                    let ident = &ep.path.segments[0].ident;
                    let name = ident.to_string();
                    if !self.is_bound(&name)
                        && let Some(lit) = self.const_scope.lookup(&name).cloned()
                    {
                        let orig_span = ident.span();
                        if let Some(replacement) = build_const_literal_expr(&lit, orig_span) {
                            let lc = orig_span.start();
                            self.record
                                .inlined_const_types
                                .insert((lc.line, lc.column), lit.ty);
                            self.record.inlined_const_names.insert(name);
                            *expr = replacement;
                        }
                    }
                }
                return;
            }
            _ => {}
        }

        if let Some(subj) = match_ascii_lower_hex_pred(expr) {
            *expr = build_canon_hex_call(subj);
        }
    }
}

fn collect_shadowing_pat_idents(pat: &syn::Pat, irrefutable: bool, out: &mut BTreeSet<String>) {
    match pat {
        syn::Pat::Ident(pi) => {
            if irrefutable || pi.mutability.is_some() || pi.by_ref.is_some() || pi.subpat.is_some()
            {
                out.insert(pi.ident.to_string());
            }
            if let Some((_, sub)) = &pi.subpat {
                collect_shadowing_pat_idents(sub, irrefutable, out);
            }
        }
        syn::Pat::Struct(ps) => {
            for field in &ps.fields {
                collect_shadowing_pat_idents(&field.pat, irrefutable, out);
            }
        }
        syn::Pat::TupleStruct(p) => {
            for elem in &p.elems {
                collect_shadowing_pat_idents(elem, irrefutable, out);
            }
        }
        syn::Pat::Tuple(p) => {
            for elem in &p.elems {
                collect_shadowing_pat_idents(elem, irrefutable, out);
            }
        }
        syn::Pat::Slice(p) => {
            for elem in &p.elems {
                collect_shadowing_pat_idents(elem, irrefutable, out);
            }
        }
        syn::Pat::Or(p) => {
            for case in &p.cases {
                collect_shadowing_pat_idents(case, irrefutable, out);
            }
        }
        syn::Pat::Paren(p) => collect_shadowing_pat_idents(&p.pat, irrefutable, out),
        syn::Pat::Reference(p) => collect_shadowing_pat_idents(&p.pat, irrefutable, out),
        syn::Pat::Type(p) => collect_shadowing_pat_idents(&p.pat, irrefutable, out),
        _ => {}
    }
}

/// Canonicalize a function body in-place (ASCII lowercase hex predicates and unshadowed
/// local primitive `const` values), returning metadata about any inlined constants.
pub(crate) fn canonicalize_fn_block(
    sig: &syn::Signature,
    block: &mut syn::Block,
    const_scope: &PrimitiveConstScope,
    pattern_consts: &ConstScope,
) -> CanonicalizeRecord {
    let mut canon = SemanticCanonicalizer::new(const_scope.clone(), pattern_consts.clone());
    canon.push_scope();
    for input in &sig.inputs {
        if let syn::FnArg::Typed(pt) = input {
            canon.bind_pat(&pt.pat, true);
        }
    }
    canon.canonicalize_block(block);
    canon.pop_scope();
    canon.record
}

// ---------------------------------------------------------------------------
// File visitor
// ---------------------------------------------------------------------------

struct FileVisitor {
    min_fn_tokens: usize,
    ctx: ItemPathContext,
    /// Pattern-resolvable items of the file, enclosing modules, and blocks.
    consts: ConstScope,
    /// Unambiguous primitive `const` values in the current module/block scope.
    const_values: PrimitiveConstScope,
    /// Stack tracking whether each enclosing `impl` block is a trait impl (`impl Trait for Ty`).
    impl_is_trait: Vec<bool>,
    /// Stack tracking the declared visibility of each enclosing `trait` block.
    trait_vis: Vec<Visibility>,
    /// Nesting depth inside function/method bodies; items declared inside a body are always `Private`.
    fn_depth: usize,
    units: Vec<ExtractedUnit>,
    type_decls: Vec<TypeDecl>,
    verus_type_shapes: Vec<TypeShape>,
}

/// Source span and identity of one unit.
struct UnitSite {
    kind: UnitKind,
    name: String,
    is_test: bool,
    visibility: Visibility,
    start_line: usize,
    end_line: usize,
}

impl ItemPathHost for FileVisitor {
    fn item_path(&mut self) -> &mut ItemPathContext {
        &mut self.ctx
    }
}

impl FileVisitor {
    /// Record the function-like unit at `unit_site`, whose attribute-free tokens are
    /// `tokens`, if it is large enough.
    fn record_fn(
        &mut self,
        unit_site: UnitSite,
        sig: &syn::Signature,
        body: &syn::Block,
        tokens: TokenStream,
    ) {
        let mut resolver = Resolver::new(Some(sig.ident.to_string()), self.consts.clone());
        resolver
            .rewrites
            .insert(span_key(&sig.ident), Rewrite::Replace(SELF_FN.to_owned()));
        resolver.visit_fn_like(sig, Some(body));
        let normalized = emit_unit(tokens, &resolver.rewrites);
        if normalized.literal_tokens.len() < self.min_fn_tokens {
            return;
        }
        self.units.push(build_unit(unit_site, normalized));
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
        visibility: site.visibility,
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
        self.consts.push(collect_mod_const_names(node));
        // Inline modules have their own isolated item scope for primitive `const` resolution.
        let mod_const_values = PrimitiveConstScope::new(collect_primitive_consts(
            node.content.iter().flat_map(|(_, items)| items.iter()),
        ));
        let prev_const_values = std::mem::replace(&mut self.const_values, mod_const_values);
        self.with_mod(node, |v| syn::visit::visit_item_mod(v, node));
        self.const_values = prev_const_values;
        self.consts.pop();
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.consts.push(collect_block_const_names(&node.stmts));
        self.const_values
            .push(collect_block_primitive_consts(&node.stmts));
        syn::visit::visit_block(self, node);
        self.const_values.pop();
        self.consts.pop();
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        let site = self.ctx.fn_site(&node.attrs, &node.sig.ident);
        let vis = if self.fn_depth > 0 {
            Visibility::Private
        } else {
            rust_visibility(&node.vis)
        };
        let mut stripped = node.clone();
        stripped.attrs.clear();
        canonicalize_fn_block(
            &stripped.sig,
            &mut stripped.block,
            &self.const_values,
            &self.consts,
        );
        let tokens = stripped.to_token_stream();
        let (start_line, end_line) = fn_lines(&node.sig, &node.block);
        let unit_site = UnitSite {
            kind: UnitKind::Function,
            name: site.symbol.clone(),
            is_test: site.is_test,
            visibility: vis,
            start_line,
            end_line,
        };
        self.record_fn(unit_site, &stripped.sig, &stripped.block, tokens);
        // Nested items inside the body (helper fns, local impls, types).
        self.fn_depth += 1;
        self.with_fn(site, |v| syn::visit::visit_item_fn(v, node));
        self.fn_depth -= 1;
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        self.impl_is_trait.push(node.trait_.is_some());
        self.with_impl(node, |v| syn::visit::visit_item_impl(v, node));
        self.impl_is_trait.pop();
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        let site = self.ctx.method_site(&node.attrs, &node.sig.ident);
        let vis = if self.fn_depth > 0 {
            Visibility::Private
        } else if self.impl_is_trait.last().copied().unwrap_or(false) {
            Visibility::Public
        } else {
            rust_visibility(&node.vis)
        };
        let mut stripped = node.clone();
        stripped.attrs.clear();
        canonicalize_fn_block(
            &stripped.sig,
            &mut stripped.block,
            &self.const_values,
            &self.consts,
        );
        let tokens = stripped.to_token_stream();
        let (start_line, end_line) = fn_lines(&node.sig, &node.block);
        let unit_site = UnitSite {
            kind: UnitKind::Method,
            name: site.symbol.clone(),
            is_test: site.is_test,
            visibility: vis,
            start_line,
            end_line,
        };
        self.record_fn(unit_site, &stripped.sig, &stripped.block, tokens);
        self.fn_depth += 1;
        self.with_fn(site, |v| syn::visit::visit_impl_item_fn(v, node));
        self.fn_depth -= 1;
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        self.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Trait,
            name: node.ident.to_string(),
            line: node.ident.span().start().line,
        });
        let vis = if self.fn_depth > 0 {
            Visibility::Private
        } else {
            rust_visibility(&node.vis)
        };
        self.trait_vis.push(vis);
        self.with_trait(node, |v| syn::visit::visit_item_trait(v, node));
        self.trait_vis.pop();
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        let Some(orig_body) = &node.default else {
            return;
        };
        let site = self.ctx.method_site(&node.attrs, &node.sig.ident);
        let vis = if self.fn_depth > 0 {
            Visibility::Private
        } else {
            self.trait_vis
                .last()
                .copied()
                .unwrap_or(Visibility::Private)
        };
        let mut stripped = node.clone();
        stripped.attrs.clear();
        if let Some(body) = &mut stripped.default {
            canonicalize_fn_block(&stripped.sig, body, &self.const_values, &self.consts);
        }
        let tokens = stripped.to_token_stream();
        if let Some(body) = &stripped.default {
            let (start_line, end_line) = fn_lines(&node.sig, orig_body);
            let unit_site = UnitSite {
                kind: UnitKind::Method,
                name: site.symbol.clone(),
                is_test: site.is_test,
                visibility: vis,
                start_line,
                end_line,
            };
            self.record_fn(unit_site, &stripped.sig, body, tokens);
        }
        self.fn_depth += 1;
        self.with_fn(site, |v| syn::visit::visit_trait_item_fn(v, node));
        self.fn_depth -= 1;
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

    fn visit_item_macro(&mut self, node: &'ast syn::ItemMacro) {
        if crate::lang::verus::is_verus_macro(node) {
            let extracted = crate::lang::verus::extract_verus_macro(
                &node.mac.tokens,
                &self.ctx.prefix(),
                self.ctx.is_test(&node.attrs),
                self.min_fn_tokens,
            );
            self.units.extend(extracted.units);
            self.type_decls.extend(extracted.type_decls);
            self.verus_type_shapes.extend(extracted.type_shapes);
        }
    }
}

/// Extract function/method units, an optional whole-file unit, domain type
/// declarations, and structural type shapes from a parsed `syn::File`.
pub fn extract_syn_file(
    file: &syn::File,
    total_lines: usize,
    min_fn_tokens: usize,
    min_file_tokens: usize,
) -> FileExtraction {
    let file_consts = ConstScope::new(collect_const_names(&file.items));
    let file_const_values = PrimitiveConstScope::new(collect_primitive_consts(&file.items));
    let mut visitor = FileVisitor {
        min_fn_tokens,
        ctx: ItemPathContext::default(),
        consts: file_consts.clone(),
        const_values: file_const_values,
        impl_is_trait: Vec::new(),
        trait_vis: Vec::new(),
        fn_depth: 0,
        units: Vec::new(),
        type_decls: Vec::new(),
        verus_type_shapes: Vec::new(),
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
            visibility: Visibility::Public,
            start_line: 1,
            end_line: lines,
        };
        visitor.units.push(build_unit(site, normalized_file));
    }

    let mut type_shapes = extract_type_shapes(file);
    type_shapes.extend(visitor.verus_type_shapes);

    FileExtraction {
        units: visitor.units,
        type_decls: visitor.type_decls,
        type_shapes,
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
        assert!(
            toks.starts_with("pub fn $SELF_FN ( $p0 : & [ u32 ] , $p1 : u32 )"),
            "{toks}"
        );
        assert!(toks.contains("let mut $l0 = $p1 ;"), "{toks}");
        assert!(toks.contains("for $l1 in $p0"), "{toks}");
    }

    #[test]
    fn differing_literals_split_strict_but_not_literal_hash() {
        let a = only_unit(
            r#"fn f(x: u32) -> String { if x > 10 { "big".to_owned() } else { format!("{} small", 1.5) } }"#,
        );
        let b = only_unit(
            r#"fn g(y: u32) -> String { if y > 99 { "huge".to_owned() } else { format!("{} tiny", 2.5) } }"#,
        );
        assert_ne!(a.strict_blake3, b.strict_blake3);
        assert_eq!(a.literal_blake3, b.literal_blake3);
        assert!(a.strict_tokens.contains(&"LIT:10".to_owned()));
        assert!(a.strict_tokens.contains(&"LIT:\"big\"".to_owned()));
        for hole in ["$INT", "$STR", "$FLOAT"] {
            assert!(
                a.normalized_tokens.contains(&hole.to_owned()),
                "missing {hole}"
            );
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
            (
                "fn f(a: u8, b: u8) -> u8 { a.wrapping_add(b) }",
                "fn f(a: u8, b: u8) -> u8 { a.wrapping_sub(b) }",
            ),
            ("fn f(a: &P) -> u8 { a.foo }", "fn f(a: &P) -> u8 { a.bar }"),
            (
                "fn f(a: &(u8, u8)) -> u8 { a.0 }",
                "fn f(a: &(u8, u8)) -> u8 { a.1 }",
            ),
            (
                "fn f(p: &str) { let _ = std::fs::read(p); }",
                "fn f(p: &str) { let _ = std::fs::write(p); }",
            ),
            (
                "fn f(x: u8) { println!(\"{}\", x); }",
                "fn f(x: u8) { eprintln!(\"{}\", x); }",
            ),
            (
                "fn f(x: u8) -> u8 { helper(x) }",
                "fn f(x: u8) -> u8 { other_helper(x) }",
            ),
        ];
        for (left, right) in pairs {
            let a = only_unit(left);
            let b = only_unit(right);
            assert_ne!(a.strict_blake3, b.strict_blake3, "{left} vs {right}");
            assert_ne!(a.literal_blake3, b.literal_blake3, "{left} vs {right}");
        }
        let u = only_unit("fn f(p: &str) { let _ = std::fs::read(p); }");
        assert!(
            u.strict_tokens
                .join(" ")
                .contains("std : : fs : : read ( $p0 )")
        );
    }

    #[test]
    fn lexical_shadowing_resolves_to_innermost_binding() {
        let shadowed = only_unit("fn f(x: u32) -> u32 { let x = x + 1; { let x = x * 2; x } }");
        let renamed = only_unit("fn g(a: u32) -> u32 { let b = a + 1; { let c = b * 2; c } }");
        assert_eq!(shadowed.strict_tokens, renamed.strict_tokens);
        assert_eq!(
            shadowed.strict_tokens.join(" "),
            "fn $SELF_FN ( $p0 : u32 ) - > u32 { let $l0 = $p0 + LIT:1 ; { let $l1 = $l0 * LIT:2 ; $l1 } }"
        );

        // After an inner block ends, the outer binding is visible again.
        let outer = only_unit("fn f(x: u32) -> u32 { { let x = 5; let _ = x; } x }");
        let toks = outer.strict_tokens.join(" ");
        assert!(
            toks.ends_with("{ { let $l0 = LIT:5 ; let _ = $l0 ; } $p0 }"),
            "{toks}"
        );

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

        let c = only_unit("fn f(o: Option<u8>) -> u8 { if let Some(v) = o { v } else { 0 } }");
        let d = only_unit(
            "fn f(o: Option<u8>) -> u8 { let mut it = o; while let Some(v) = it { it = None; let _ = v; } 0 }",
        );
        assert!(
            c.strict_tokens
                .join(" ")
                .contains("if let Some ( $l0 ) = $p0 { $l0 }")
        );
        assert!(
            d.strict_tokens
                .join(" ")
                .contains("while let Some ( $l1 ) = $l0")
        );
    }

    #[test]
    fn macro_arguments_resolve_bindings() {
        let a = only_unit(
            "fn f(name: &str, n: usize) { println!(\"{} {}\", name, n); let v = vec![n; 3]; drop(v); }",
        );
        let b = only_unit(
            "fn f(label: &str, k: usize) { println!(\"{} {}\", label, k); let w = vec![k; 3]; drop(w); }",
        );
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
        let b = only_unit(
            "fn factorial(m: u64) -> u64 { if m == 0 { 1 } else { m * factorial(m - 1) } }",
        );
        assert_eq!(a.strict_blake3, b.strict_blake3);
        assert!(
            a.strict_tokens
                .join(" ")
                .contains("$SELF_FN ( $p0 - LIT:1 )")
        );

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
        let a = only_unit(
            "/// Adds one.\n#[inline]\nfn f(x: u8) -> u8 {\n    /// inner\n    let y = x + 1;\n    y\n}",
        );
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
        assert_eq!(
            unit_named(&units, "<Foo as Greet>::name").kind,
            UnitKind::Method
        );
        assert!(units.iter().all(|u| u.symbol_name != "Foo::name"));
        assert_eq!(unit_named(&units, "inner::helper").kind, UnitKind::Function);
        assert_eq!(
            unit_named(&units, "inner::helper::nested").kind,
            UnitKind::Function
        );

        assert!(!is_test("Greet::hello"));
        assert!(!is_test("inner::helper"));
        assert!(!is_test("prod_only"));
        assert!(is_test("top_level_test"));
        assert!(is_test("tests::util"));
        assert!(is_test("tests::runs"));
    }

    #[test]
    fn extraction_includes_type_shapes() {
        let file =
            syn::parse_file("struct A { x: u8, y: u8 } enum E { P, Q } trait T { fn t(&self); }")
                .expect("parses");
        let ex = extract_syn_file(&file, 1, 0, usize::MAX);
        assert_eq!(ex.type_shapes.len(), 3);
        assert_eq!(ex.type_decls.len(), 3);
    }

    #[test]
    fn legacy_normalizer_preserves_name_positions() {
        let file: syn::ItemFn = syn::parse_str(
            "fn f(a: u8) -> u8 { a.wrapping_add(std::cmp::max(a, 1)); println!(\"x\"); a }",
        )
        .expect("parses");
        let toks = normalize_token_stream(file.to_token_stream()).join(" ");
        assert!(toks.contains(". wrapping_add"), "{toks}");
        assert!(toks.contains("std : : cmp : : max"), "{toks}");
        assert!(toks.contains("println !"), "{toks}");
        assert!(toks.contains("fn $v0 ( $v1 : u8 )"), "{toks}");
    }

    #[test]
    fn lowercase_const_patterns_are_not_fresh_bindings() {
        let one =
            only_unit("const one: u8 = 1;\nfn f(x: u8) -> u8 { match x { one => 10, _ => 20 } }");
        let two =
            only_unit("const two: u8 = 2;\nfn f(y: u8) -> u8 { match y { two => 10, _ => 20 } }");
        assert_ne!(one.strict_blake3, two.strict_blake3);
        assert_ne!(one.literal_blake3, two.literal_blake3);
        assert!(
            one.strict_tokens.join(" ").contains("match $p0 { one = >"),
            "{:?}",
            one.strict_tokens
        );

        // Block-local and enclosing-module consts are visible; statics too.
        let block =
            only_unit("fn f(x: u8) -> u8 { const one: u8 = 1; match x { one => 10, _ => 20 } }");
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
        let sibling =
            only_unit("fn f(x: u8) -> u8 { { const one: u8 = 1; } match x { one => one, } }");
        assert!(
            sibling
                .strict_tokens
                .join(" ")
                .contains("{ $l0 = > $l0 , }")
        );
        // `ref`/`mut`/`@` forms are always bindings (they cannot name a const).
        let by_ref =
            only_unit("const one: u8 = 1;\nfn f(x: u8) -> u8 { match x { ref one => *one } }");
        assert!(by_ref.strict_tokens.join(" ").contains("ref $l0 = > * $l0"));
    }

    #[test]
    fn ast_parsed_macros_pin_shorthands_matches_guards_and_named_format_args() {
        let left = only_unit(
            "fn a(x: u8, y: u8) -> Vec<Pair> { let a = x; let b = y; vec![Pair { a, b }; 3] }",
        );
        let right = only_unit(
            "fn b(x: u8, y: u8) -> Vec<Pair> { let b = x; let a = y; vec![Pair { b, a }; 3] }",
        );
        assert_ne!(left.strict_blake3, right.strict_blake3);
        assert_ne!(left.literal_blake3, right.literal_blake3);

        let m1 = only_unit("fn a(x: Option<u8>) -> bool { matches!(x, Some(v) if v > 0) }");
        let m2 = only_unit("fn b(y: Option<u8>) -> bool { matches!(y, Some(w) if w > 0) }");
        assert_eq!(m1.strict_blake3, m2.strict_blake3);

        let f1 = only_unit(
            r#"fn a(p: u8) -> String { let val = 1u8; let x = p; format!("{val}", val = x) }"#,
        );
        let f2 = only_unit(
            r#"fn b(q: u8) -> String { let tmp = 1u8; let y = q; format!("{val}", val = y) }"#,
        );
        assert_eq!(f1.strict_blake3, f2.strict_blake3);
        assert!(
            f1.strict_tokens.join(" ").contains("val = $l1"),
            "{:?}",
            f1.strict_tokens
        );
    }

    #[test]
    fn visibility_extracted_for_fns_methods_traits_nested_items_and_file() {
        let src = r#"
            pub fn top_pub(x: u8) -> u8 {
                pub fn nested_in_body(y: u8) -> u8 { y }
                nested_in_body(x)
            }
            pub(crate) fn top_crate(x: u8) -> u8 { x }
            fn top_priv(x: u8) -> u8 { x }
            mod inner {
                pub fn mod_pub(x: u8) -> u8 { x }
                fn mod_priv(x: u8) -> u8 { x }
            }
            pub struct S;
            impl S {
                pub fn inherent_pub(&self) -> u8 { 1 }
                pub(super) fn inherent_restricted(&self) -> u8 { 2 }
                fn inherent_priv(&self) -> u8 { 3 }
            }
            pub trait PubTrait {
                fn default_pub(&self) -> u8 { 4 }
                fn req(&self) -> u8;
            }
            trait PrivTrait {
                fn default_priv(&self) -> u8 { 5 }
            }
            impl PubTrait for S {
                fn req(&self) -> u8 { 6 }
            }
        "#;
        let file = syn::parse_file(src).expect("parses");
        let ex = extract_syn_file(&file, src.lines().count(), 0, 0);
        let vis = |name: &str| unit_named(&ex.units, name).visibility;

        assert_eq!(vis("top_pub"), Visibility::Public);
        assert_eq!(vis("top_pub::nested_in_body"), Visibility::Private);
        assert_eq!(vis("top_crate"), Visibility::Restricted);
        assert_eq!(vis("top_priv"), Visibility::Private);
        assert_eq!(vis("inner::mod_pub"), Visibility::Public);
        assert_eq!(vis("inner::mod_priv"), Visibility::Private);
        assert_eq!(vis("S::inherent_pub"), Visibility::Public);
        assert_eq!(vis("S::inherent_restricted"), Visibility::Restricted);
        assert_eq!(vis("S::inherent_priv"), Visibility::Private);
        assert_eq!(vis("PubTrait::default_pub"), Visibility::Public);
        assert_eq!(vis("PrivTrait::default_priv"), Visibility::Private);
        assert_eq!(vis("<S as PubTrait>::req"), Visibility::Public);
        assert_eq!(vis("<file>"), Visibility::Public);

        // Legacy JSON without `visibility` defaults cleanly to `Private`.
        let mut val = serde_json::to_value(unit_named(&ex.units, "top_pub")).expect("to_value");
        assert_eq!(val["visibility"], "public");
        if let Some(obj) = val.as_object_mut() {
            obj.remove("visibility");
        }
        let legacy: ExtractedUnit = serde_json::from_value(val).expect("legacy unit");
        assert_eq!(legacy.visibility, Visibility::Private);
    }

    #[test]
    fn ascii_lower_hex_predicates_canonicalize_across_idioms_for_u8_and_char() {
        let byte_idioms = [
            "fn f(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| (b'a'..=b'f').contains(&b) || b.is_ascii_digit()) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| matches!(b, b'a'..=b'f' | b'0'..=b'9')) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| !b.is_ascii_uppercase() && b.is_ascii_hexdigit()) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| (b'0'..=b'9').contains(&b) || (b'a'..=b'f').contains(&b)) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f')) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| matches!(b, b'a'..=b'f') || b.is_ascii_digit()) }",
        ];
        let baseline = only_unit(byte_idioms[0]);
        for src in &byte_idioms[1..] {
            let u = only_unit(src);
            assert_eq!(
                baseline.strict_blake3, u.strict_blake3,
                "byte idiom mismatch for {src}: {:?} vs {:?}",
                baseline.strict_tokens, u.strict_tokens
            );
            assert_eq!(baseline.literal_blake3, u.literal_blake3, "{src}");
        }

        let char_idioms = [
            "fn f(s: &str) -> bool { s.chars().all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)) }",
            "fn f(s: &str) -> bool { s.chars().all(|c| ('a'..='f').contains(&c) || c.is_ascii_digit()) }",
            "fn f(s: &str) -> bool { s.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f')) }",
            "fn f(s: &str) -> bool { s.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()) }",
            "fn f(s: &str) -> bool { s.chars().all(|c| ('0'..='9').contains(&c) || ('a'..='f').contains(&c)) }",
            "fn f(s: &str) -> bool { s.chars().all(|c| c.is_ascii_digit() || matches!(c, 'a'..='f')) }",
        ];
        let char_base = only_unit(char_idioms[0]);
        for src in &char_idioms[1..] {
            let u = only_unit(src);
            assert_eq!(char_base.strict_blake3, u.strict_blake3, "{src}");
        }

        // Non-equivalent predicates must NOT collide with lowercase hex.
        let non_equiv = [
            "fn f(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_hexdigit()) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'g').contains(&b)) }",
            "fn f(s: &str) -> bool { s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'A'..=b'F')) }",
        ];
        for src in non_equiv {
            let u = only_unit(src);
            assert_ne!(baseline.strict_blake3, u.strict_blake3, "{src}");
        }
    }

    #[test]
    fn local_primitive_const_inlining_respects_shadowing_and_ambiguity() {
        let with_const = only_unit(
            "const BLAKE3_HEX_LEN: usize = 64;\nconst PREFIX: &str = \"blake3:\";\nfn f(s: &str) -> bool { s.strip_prefix(PREFIX).is_some_and(|h| h.len() == BLAKE3_HEX_LEN) }",
        );
        let with_lit = only_unit(
            "fn g(s: &str) -> bool { s.strip_prefix(\"blake3:\").is_some_and(|h| h.len() == 64) }",
        );
        assert_eq!(with_const.strict_blake3, with_lit.strict_blake3);
        assert_eq!(with_const.literal_blake3, with_lit.literal_blake3);

        // Shadowed by local or parameter: never inlined.
        let shadowed_param = only_unit(
            "const LEN: usize = 64;\nfn f(s: &str, LEN: usize) -> bool { s.len() == LEN }",
        );
        let literal_two_arg = only_unit("fn g(s: &str, n: usize) -> bool { s.len() == 64 }");
        assert_ne!(shadowed_param.strict_blake3, literal_two_arg.strict_blake3);

        let shadowed_local = only_unit(
            "const LEN: usize = 64;\nfn f(s: &str) -> bool { let LEN = 32; s.len() == LEN }",
        );
        assert!(!shadowed_local.strict_tokens.join(" ").ends_with("LIT:64 }"));

        // `#[cfg]`-gated or duplicate consts are never inlined.
        let cfg_const = only_unit(
            "#[cfg(unix)]\nconst LEN: usize = 64;\nfn f(s: &str) -> bool { s.len() == LEN }",
        );
        let plain_lit = only_unit("fn f(s: &str) -> bool { s.len() == 64 }");
        assert_ne!(cfg_const.strict_blake3, plain_lit.strict_blake3);

        let dup_const = only_unit(
            "const LEN: usize = 64;\nconst LEN: usize = 32;\nfn f(s: &str) -> bool { s.len() == LEN }",
        );
        assert_ne!(dup_const.strict_blake3, plain_lit.strict_blake3);
    }

    #[test]
    fn wave27_const_arithmetic_folding_and_fail_closed_guards() {
        let src = r#"
            const BLAKE3_HEX_LENGTH: usize = blake3::OUT_LEN * 2;
            const SHA256_HEX_LENGTH: usize = sha2::Sha256::OUTPUT_SIZE * 2;
            const MAX_BYTES: usize = 4 * 1024;
            const OUT_OF_ORDER_A: usize = OUT_OF_ORDER_B * 2;
            const OUT_OF_ORDER_B: usize = OUT_OF_ORDER_C + 1;
            const OUT_OF_ORDER_C: usize = 31;
            const SHIFTED: usize = (1usize << 10) + (256 >> 2);
            const CAST_EXPR: usize = (32u32 as usize) * 2;
            const NEG_EXPR: i64 = -(4 * 1024);
            const DIV_REM: u32 = (100 / 3) + (100 % 7);

            // Fail-closed cases:
            const DIV_ZERO: usize = 10 / 0;
            const REM_ZERO: usize = 10 % 0;
            const BAD_SHIFT: usize = 1 << 64;
            const OVERFLOW_U8: u8 = 200 + 200;
            const NEG_TO_UNSIGNED: usize = (-1i32) as usize;
            const UNKNOWN_PATH: usize = unknown_crate::OUT_LEN * 2;
            const CYCLE_A: usize = CYCLE_B;
            const CYCLE_B: usize = CYCLE_A;
        "#;
        let file = syn::parse_file(src).expect("parses");
        let consts = collect_primitive_consts(&file.items);

        let get_val = |name: &str| {
            consts
                .get(name)
                .and_then(|v| v.as_ref())
                .map(|c| c.rust_expr.as_str())
        };
        assert_eq!(get_val("BLAKE3_HEX_LENGTH"), Some("64"));
        assert_eq!(get_val("SHA256_HEX_LENGTH"), Some("64"));
        assert_eq!(get_val("MAX_BYTES"), Some("4096"));
        assert_eq!(get_val("OUT_OF_ORDER_A"), Some("64"));
        assert_eq!(get_val("OUT_OF_ORDER_B"), Some("32"));
        assert_eq!(get_val("OUT_OF_ORDER_C"), Some("31"));
        assert_eq!(get_val("SHIFTED"), Some("1088"));
        assert_eq!(get_val("CAST_EXPR"), Some("64"));
        assert_eq!(get_val("NEG_EXPR"), Some("-4096"));
        assert_eq!(get_val("DIV_REM"), Some("35"));

        for bad in [
            "DIV_ZERO",
            "REM_ZERO",
            "BAD_SHIFT",
            "OVERFLOW_U8",
            "NEG_TO_UNSIGNED",
            "UNKNOWN_PATH",
            "CYCLE_A",
            "CYCLE_B",
        ] {
            assert_eq!(get_val(bad), None, "expected `{bad}` to fail closed");
        }

        // Canonicalization uses the folded constant value so it matches the bare literal.
        let with_folded = only_unit(
            "const BLAKE3_HEX_LENGTH: usize = blake3::OUT_LEN * 2;\nfn f(s: &str) -> bool { s.len() == BLAKE3_HEX_LENGTH }",
        );
        let with_lit = only_unit("fn g(s: &str) -> bool { s.len() == 64 }");
        assert_eq!(with_folded.strict_blake3, with_lit.strict_blake3);
    }
}
