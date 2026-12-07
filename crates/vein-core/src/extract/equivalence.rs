//! Scope-aware strict alpha-equivalence checking for top-level functions.
//!
//! Two functions are strictly alpha-equivalent when their bodies are token-for-token
//! identical after every *bound* identifier is replaced by a positional tag:
//! parameters become `$arg{N}` and every local binding site (`let`, closure parameters,
//! `for` patterns, `match` arms, `if let` / `while let`) receives a fresh `$local{N}` tag.
//! Uses are resolved through a lexical scope stack, so shadowed bindings inside blocks,
//! closures, and match arms resolve to the innermost binding, while free identifiers
//! (functions, constants, types, fields, methods) keep their literal names.

use std::collections::HashMap;

use proc_macro2::{Delimiter, Ident, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::Visit;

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

fn has_blocked_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || a.path().is_ident("bench")
            || a.path().is_ident("no_mangle")
            || a.path().is_ident("export_name")
    })
}

fn tokens_of<T: ToTokens>(node: &T) -> String {
    node.to_token_stream().to_string()
}

fn check_signatures(left: &syn::ItemFn, right: &syn::ItemFn) -> Result<(), String> {
    if has_blocked_attr(&left.attrs) || has_blocked_attr(&right.attrs) {
        return Err(
            "test, bench, or FFI-exported functions are excluded from auto-delegation".to_owned(),
        );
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
pub(super) fn check_strict_alpha_equivalence(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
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

    let left_norm = strict_normalize_body(left);
    let right_norm = strict_normalize_body(right);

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
#[derive(Default)]
struct PatBinders {
    binders: Vec<(Ident, bool)>,
}

impl<'ast> Visit<'ast> for PatBinders {
    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        if is_binding_name(&node.ident.to_string()) {
            self.binders.push((node.ident.clone(), false));
        }
        syn::visit::visit_pat_ident(self, node);
    }

    fn visit_field_pat(&mut self, node: &'ast syn::FieldPat) {
        if node.colon_token.is_none()
            && let syn::Pat::Ident(pat_ident) = node.pat.as_ref()
        {
            self.binders.push((pat_ident.ident.clone(), true));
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
    scopes: Vec<Vec<Binding>>,
    next_local: usize,
    resolved: HashMap<SpanKey, String>,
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

    fn bind_pat(&mut self, pat: &syn::Pat) {
        let mut collector = PatBinders::default();
        collector.visit_pat(pat);
        for (ident, shorthand) in collector.binders {
            let tag = format!("$local{}", self.next_local);
            self.next_local += 1;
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

    /// Resolve identifiers inside unparsed macro token trees against the current scope.
    fn resolve_macro_tokens(&mut self, stream: TokenStream) {
        let trees: Vec<TokenTree> = stream.into_iter().collect();
        for (idx, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Group(g) => self.resolve_macro_tokens(g.stream()),
                TokenTree::Ident(id) => {
                    let ctx = IdentContext::at(&trees, idx);
                    if !ctx.is_path_or_member() && !ctx.next_is_bang && !ctx.next_is_single_colon {
                        self.resolve_use(id, false);
                    }
                }
                TokenTree::Literal(lit) => self.resolve_format_captures(lit),
                TokenTree::Punct(_) => {}
            }
        }
    }

    /// Attach resolved tags of inline format captures (`"{name}"`) to the literal token so
    /// that captures of differently-bound locals never compare equal.
    fn resolve_format_captures(&mut self, lit: &proc_macro2::Literal) {
        let text = lit.to_string();
        if !(text.starts_with('"') || text.starts_with('r')) {
            return;
        }
        let tags: Vec<String> = inline_format_captures(&text)
            .into_iter()
            .filter_map(|name| self.lookup(&name).map(str::to_owned))
            .collect();
        if !tags.is_empty() {
            self.resolved
                .insert(span_key(lit.span()), format!("FMTCAP:{}", tags.join(",")));
        }
    }
}

/// Names captured inline by a format string literal (`{name}` / `{name:?}`).
fn inline_format_captures(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut names = Vec::new();
    let mut i = 0usize;
    while i < chars.len() {
        if chars[i] != '{' {
            i += 1;
            continue;
        }
        if chars.get(i + 1) == Some(&'{') {
            i += 2;
            continue;
        }
        let start = i + 1;
        let mut end = start;
        while end < chars.len() && (chars[end].is_ascii_alphanumeric() || chars[end] == '_') {
            end += 1;
        }
        let is_ident_start = chars
            .get(start)
            .is_some_and(|c| c.is_ascii_alphabetic() || *c == '_');
        if end > start && is_ident_start && matches!(chars.get(end), Some('}' | ':')) {
            names.push(chars[start..end].iter().collect());
        }
        i = end.max(i + 1);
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
        self.bind_pat(&node.pat);
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {
        // Nested items cannot capture locals; their identifiers stay literal.
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.push_scope();
        for input in &node.inputs {
            self.bind_pat(input);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.push_scope();
        self.bind_pat(&node.pat);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        self.push_scope();
        self.bind_pat(&node.pat);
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
        self.bind_pat(&node.pat);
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
        self.resolve_macro_tokens(node.tokens.clone());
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

    fn is_path_or_member(&self) -> bool {
        self.prev_is_dot || self.prev_is_path || self.next_is_path
    }
}

/// Token-walking normalizer state: emits resolved tags for bound identifiers and keeps
/// literal names for free identifiers.
struct StrictNormContext<'a> {
    self_fn_name: String,
    resolved: &'a HashMap<SpanKey, String>,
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

fn strict_normalize_body(func: &syn::ItemFn) -> StrictNormalizedBody {
    let mut resolver = ScopeResolver::default();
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

    let mut ctx = StrictNormContext {
        self_fn_name: func.sig.ident.to_string(),
        resolved: &resolver.resolved,
        out: StrictNormalizedBody::default(),
    };
    ctx.walk(func.block.to_token_stream());
    ctx.out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(left: &str, right: &str) -> EquivalenceCheck {
        let l: syn::ItemFn = syn::parse_str(left).unwrap();
        let r: syn::ItemFn = syn::parse_str(right).unwrap();
        check_strict_alpha_equivalence(&l, &r)
    }

    fn is_strict(result: &EquivalenceCheck) -> bool {
        matches!(result, EquivalenceCheck::StrictMatch)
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
}
