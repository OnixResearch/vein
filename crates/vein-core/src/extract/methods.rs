//! Module-scope item lookup (file root and nested inline `mod`s), same-`impl` method
//! delegation checks, and private call-site inlining analysis.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{LineColumn, TokenStream, TokenTree};
use quote::ToTokens;
use syn::ext::IdentExt;
use syn::visit::Visit;

use super::edits::{block_byte_span, fn_item_start_byte, line_col_to_byte_offset};
use super::equivalence::{check_macro_path, check_macro_tokens};
use crate::index::CodeUnitRef;

/// Placeholder name given to both sides of a method comparison so a bare call to a free
/// function sharing a method's name is never mistaken for self-recursion.
const METHOD_SELF_PLACEHOLDER: &str = "__vein_method_self__";

/// A free function declared at module scope: the file root or a nested inline `mod`.
pub(super) struct ModuleFn<'a> {
    pub func: &'a syn::ItemFn,
    /// Inline module path from the file root (empty for top-level items).
    pub module: Vec<String>,
}

/// A method declared in an `impl` block at module scope.
pub(super) struct ImplMethod<'a> {
    pub method: &'a syn::ImplItemFn,
    pub imp: &'a syn::ItemImpl,
    pub module: Vec<String>,
}

pub(crate) fn qualify(module: &[String], name: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else {
        format!("{}::{name}", module.join("::"))
    }
}

/// Walk `items` and every inline `mod` nested in them (never function bodies).
pub(crate) fn walk_modules<'a>(
    items: &'a [syn::Item],
    module: &mut Vec<String>,
    f: &mut impl FnMut(&'a syn::Item, &[String]),
) {
    for item in items {
        f(item, module);
        if let syn::Item::Mod(m) = item
            && let Some((_, inner)) = &m.content
        {
            module.push(m.ident.to_string());
            walk_modules(inner, module, f);
            module.pop();
        }
    }
}

fn single<T>(mut found: Vec<T>) -> Option<T> {
    if found.len() == 1 { found.pop() } else { None }
}

/// The unique module-scope free function identified by `u` (symbol `mod::path::name`).
pub(super) fn find_module_fn<'a>(file: &'a syn::File, u: &CodeUnitRef) -> Option<ModuleFn<'a>> {
    let mut found = Vec::new();
    walk_modules(&file.items, &mut Vec::new(), &mut |item, module| {
        if let syn::Item::Fn(f) = item
            && f.sig.ident.span().start().line == u.start_line
            && qualify(module, &f.sig.ident.to_string()) == u.symbol
        {
            found.push(ModuleFn {
                func: f,
                module: module.to_vec(),
            });
        }
    });
    single(found)
}

/// The unique `impl` method identified by `u` (symbol `mod::path::<impl ty>::name`).
pub(super) fn find_impl_method<'a>(file: &'a syn::File, u: &CodeUnitRef) -> Option<ImplMethod<'a>> {
    let mut found = Vec::new();
    walk_modules(&file.items, &mut Vec::new(), &mut |item, module| {
        let syn::Item::Impl(imp) = item else {
            return;
        };
        let prefix = qualify(module, "");
        for impl_item in &imp.items {
            if let syn::ImplItem::Fn(method) = impl_item
                && method.sig.ident.span().start().line == u.start_line
                && u.symbol.starts_with(&prefix)
                && u.symbol.ends_with(&format!("::{}", method.sig.ident))
            {
                found.push(ImplMethod {
                    method,
                    imp,
                    module: module.to_vec(),
                });
            }
        }
    });
    single(found)
}

/// Items of the unique inline module at `path` (`[]` is the file root).
pub(super) fn module_items<'a>(file: &'a syn::File, path: &[String]) -> Option<&'a [syn::Item]> {
    if path.is_empty() {
        return Some(&file.items);
    }
    let mut found = Vec::new();
    walk_modules(&file.items, &mut Vec::new(), &mut |item, module| {
        if let syn::Item::Mod(m) = item
            && let Some((_, inner)) = &m.content
            && module.len() + 1 == path.len()
            && path.starts_with(module)
            && path.last().is_some_and(|last| m.ident == last)
        {
            found.push(inner.as_slice());
        }
    });
    single(found)
}

/// Visibility of the function or method identified by `u`, if it can be located.
pub(super) fn unit_visibility<'a>(
    file: &'a syn::File,
    u: &CodeUnitRef,
) -> Option<&'a syn::Visibility> {
    find_module_fn(file, u)
        .map(|f| &f.func.vis)
        .or_else(|| find_impl_method(file, u).map(|m| &m.method.vis))
}

/// Why a same-file method pair cannot be delegated.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum MethodRejection {
    /// Not two methods of one inherent `impl` block.
    NotSameInherentImpl(String),
    /// Same inherent `impl`, but the signatures cannot be delegated mechanically.
    Unsupported(String),
}

/// A method seen as a free function for strict alpha-equivalence: receiver removed and
/// name replaced by a shared placeholder.
pub(super) struct MethodView {
    pub func: syn::ItemFn,
    pub has_receiver: bool,
}

pub(super) fn method_view(method: &syn::ImplItemFn) -> MethodView {
    let mut sig = method.sig.clone();
    let has_receiver = sig.receiver().is_some();
    sig.inputs = sig
        .inputs
        .into_iter()
        .filter(|arg| !matches!(arg, syn::FnArg::Receiver(_)))
        .collect();
    sig.ident = syn::Ident::new(METHOD_SELF_PLACEHOLDER, method.sig.ident.span());
    MethodView {
        func: syn::ItemFn {
            attrs: method.attrs.clone(),
            vis: method.vis.clone(),
            sig,
            block: Box::new(method.block.clone()),
        },
        has_receiver,
    }
}

/// Check that `canon` and `dup` live in the same inherent `impl` block and have identical
/// receivers, so `dup` can delegate to `canon` through `Self::`.
pub(super) fn check_same_impl_pair(
    canon: &ImplMethod<'_>,
    dup: &ImplMethod<'_>,
) -> Result<(), MethodRejection> {
    if !std::ptr::eq(canon.imp, dup.imp) {
        return Err(MethodRejection::NotSameInherentImpl(
            "methods live in different `impl` blocks".to_owned(),
        ));
    }
    if canon.imp.trait_.is_some() {
        return Err(MethodRejection::NotSameInherentImpl(
            "trait `impl` methods implement a required interface and are never rewritten"
                .to_owned(),
        ));
    }
    if canon.method.defaultness.is_some() || dup.method.defaultness.is_some() {
        return Err(MethodRejection::Unsupported(
            "specializable `default fn` methods are not rewritten".to_owned(),
        ));
    }
    let receiver = |m: &syn::ImplItemFn| m.sig.receiver().map(|r| r.to_token_stream().to_string());
    if receiver(canon.method) != receiver(dup.method) {
        return Err(MethodRejection::Unsupported(
            "method receivers differ".to_owned(),
        ));
    }
    if is_trivial_constant_block(&canon.method.block)
        || is_trivial_constant_block(&dup.method.block)
    {
        return Err(MethodRejection::Unsupported(
            "method body is a trivial constant/literal expression; delegating it adds overhead and conflates distinct predicates"
                .to_owned(),
        ));
    }
    Ok(())
}

/// Strip outer grouping parens, invisible groups, single-expression blocks, and `return`.
fn unwrap_trivial_expr(mut expr: &syn::Expr) -> Option<&syn::Expr> {
    loop {
        match expr {
            syn::Expr::Paren(p) if p.attrs.is_empty() => expr = &p.expr,
            syn::Expr::Group(g) if g.attrs.is_empty() => expr = &g.expr,
            syn::Expr::Return(r) if r.attrs.is_empty() => expr = r.expr.as_deref()?,
            syn::Expr::Block(b) if b.attrs.is_empty() && b.label.is_none() => {
                let [syn::Stmt::Expr(inner, _)] = b.block.stmts.as_slice() else {
                    return None;
                };
                expr = inner;
            }
            _ => return Some(expr),
        }
    }
}

fn is_screaming_const_ident(name: &str) -> bool {
    !name.is_empty()
        && name.chars().any(|c| c.is_ascii_uppercase())
        && name
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

/// Whether `expr` is a trivial constant/literal expression (`true`, `false`, numeric/char/str/byte
/// literal, negated literal, unit `()`, `None`, `Ok(())`, `Some(<const>)`, `Err(<const>)`,
/// `Default::default()`, empty `&[]`, or a `SCREAMING_CONST` path).
pub(super) fn is_trivial_constant_expr(expr: &syn::Expr) -> bool {
    let Some(inner) = unwrap_trivial_expr(expr) else {
        return false;
    };
    match inner {
        syn::Expr::Lit(el) => el.attrs.is_empty(),
        syn::Expr::Unary(u)
            if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Neg(_) | syn::UnOp::Not(_)) =>
        {
            is_trivial_constant_expr(&u.expr)
        }
        syn::Expr::Tuple(t) if t.attrs.is_empty() => t.elems.iter().all(is_trivial_constant_expr),
        syn::Expr::Reference(r) if r.attrs.is_empty() && r.mutability.is_none() => {
            is_trivial_constant_expr(&r.expr)
        }
        syn::Expr::Array(a) if a.attrs.is_empty() => a.elems.iter().all(is_trivial_constant_expr),
        syn::Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() => {
            p.path.segments.last().is_some_and(|seg| {
                let name = seg.ident.unraw().to_string();
                name == "None" || is_screaming_const_ident(&name)
            })
        }
        syn::Expr::Call(c) if c.attrs.is_empty() => {
            let syn::Expr::Path(p) = c.func.as_ref() else {
                return false;
            };
            if !p.attrs.is_empty() || p.qself.is_some() {
                return false;
            }
            let Some(last) = p.path.segments.last() else {
                return false;
            };
            let name = last.ident.unraw().to_string();
            match name.as_str() {
                "Some" | "Ok" | "Err" => c.args.iter().all(is_trivial_constant_expr),
                "default" => c.args.is_empty() && p.path.segments.len() >= 2,
                _ => false,
            }
        }
        _ => false,
    }
}

/// Whether `block` consists solely of a single trivial constant/literal expression.
pub(super) fn is_trivial_constant_block(block: &syn::Block) -> bool {
    matches!(
        block.stmts.as_slice(),
        [syn::Stmt::Expr(expr, _)] if is_trivial_constant_expr(expr)
    )
}

fn is_bare_self_field_projection(expr: &syn::Expr) -> bool {
    let Some(inner) = unwrap_trivial_expr(expr) else {
        return false;
    };
    matches!(
        inner,
        syn::Expr::Field(f)
            if f.attrs.is_empty()
                && unwrap_trivial_expr(&f.base).is_some_and(|base| {
                    matches!(
                        base,
                        syn::Expr::Path(p)
                            if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident("self")
                    )
                })
    )
}

/// Whether `block` is a trivial 1-expression field getter (`self.field`, `*self.field`,
/// `&self.field`, `&mut self.field`, optionally parenthesized or `return`ed).
pub(super) fn is_trivial_field_getter_block(block: &syn::Block) -> bool {
    let [syn::Stmt::Expr(first, _)] = block.stmts.as_slice() else {
        return false;
    };
    let Some(inner) = unwrap_trivial_expr(first) else {
        return false;
    };
    if is_bare_self_field_projection(inner) {
        return true;
    }
    match inner {
        syn::Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Deref(_)) => {
            is_bare_self_field_projection(&u.expr)
        }
        syn::Expr::Reference(r) if r.attrs.is_empty() => is_bare_self_field_projection(&r.expr),
        _ => false,
    }
}

fn count_stream_leaf_tokens(stream: TokenStream) -> usize {
    let mut count = 0usize;
    for tree in stream {
        match tree {
            TokenTree::Group(g) => count += count_stream_leaf_tokens(g.stream()),
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => count += 1,
        }
    }
    count
}

/// Number of flattened leaf tokens in `block`'s statements (excluding the outer braces and
/// the enclosing function/method signature).
pub(super) fn block_body_token_count(block: &syn::Block) -> usize {
    block
        .stmts
        .iter()
        .map(|stmt| count_stream_leaf_tokens(stmt.to_token_stream()))
        .sum()
}

/// UFCS call path for delegating to `canon` from a method of the same `impl` block.
///
/// Using `Self::name` instead of `self.name` avoids `E0034` method-resolution ambiguity
/// on smart-pointer receivers (`Pin<&mut Self>`, `Box<Self>`, `Arc<Self>`) and `Deref`
/// targets.
pub(super) fn method_call_target(canon: &syn::ImplItemFn) -> String {
    format!("Self::{}", canon.sig.ident)
}

// ---------------------------------------------------------------------------
// Private call-site inlining
// ---------------------------------------------------------------------------

type SpanKey = (usize, usize);

fn key(lc: LineColumn) -> SpanKey {
    (lc.line, lc.column)
}

/// Direct single-segment calls `name(..)` / `name::<..>(..)` made from code that belongs
/// to `target_module` itself (not a child module, not a module declared inside a block).
struct CallScan<'n> {
    name: &'n str,
    target_module: &'n [String],
    module: Vec<String>,
    block_depth: usize,
    /// Start -> end of each call's name token.
    calls: BTreeMap<SpanKey, SpanKey>,
    block_use: bool,
}

impl<'n> CallScan<'n> {
    fn run(file: &syn::File, name: &'n str, target_module: &'n [String]) -> Self {
        let mut scan = Self {
            name,
            target_module,
            module: Vec::new(),
            block_depth: 0,
            calls: BTreeMap::new(),
            block_use: false,
        };
        scan.visit_file(file);
        scan
    }
}

impl<'ast> Visit<'ast> for CallScan<'_> {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        let saved_depth = std::mem::replace(&mut self.block_depth, 0);
        let pushed = if saved_depth > 0 { 2 } else { 1 };
        if saved_depth > 0 {
            // Modules declared inside blocks never share a path with a file-level module.
            self.module.push("{block}".to_owned());
        }
        self.module.push(node.ident.unraw().to_string());
        syn::visit::visit_item_mod(self, node);
        for _ in 0..pushed {
            self.module.pop();
        }
        self.block_depth = saved_depth;
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        if node
            .stmts
            .iter()
            .any(|s| matches!(s, syn::Stmt::Item(syn::Item::Use(_))))
        {
            self.block_use = true;
        }
        self.block_depth += 1;
        syn::visit::visit_block(self, node);
        self.block_depth -= 1;
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if self.module == self.target_module
            && let syn::Expr::Path(p) = node.func.as_ref()
            && p.qself.is_none()
            && p.path.leading_colon.is_none()
            && p.path.segments.len() == 1
            && let Some(seg) = p.path.segments.first()
            && seg.ident.unraw() == self.name
            && !matches!(seg.arguments, syn::PathArguments::Parenthesized(_))
        {
            self.calls
                .insert(key(seg.ident.span().start()), key(seg.ident.span().end()));
        }
        syn::visit::visit_expr_call(self, node);
    }
}

/// Span keys of every identifier token named `name` (including macro inputs).
fn ident_occurrences(stream: TokenStream, name: &str, out: &mut BTreeSet<SpanKey>) {
    for tree in stream {
        match tree {
            TokenTree::Group(g) => ident_occurrences(g.stream(), name, out),
            TokenTree::Ident(id) if id.unraw() == name => {
                out.insert(key(id.span().start()));
            }
            TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_) => {}
        }
    }
}

/// Whether every mention of `def`'s name in `file` is either its definition or a direct
/// call from its own module, returning those call sites (name token start -> end).
fn direct_calls_only(
    file: &syn::File,
    module: &[String],
    def: &syn::ItemFn,
) -> Result<BTreeMap<SpanKey, SpanKey>, String> {
    let name = def.sig.ident.unraw().to_string();
    let scan = CallScan::run(file, &name, module);
    if scan.block_use {
        return Err(
            "file contains block-level `use` items that may shadow module items".to_owned(),
        );
    }
    let mut mentions = BTreeSet::new();
    ident_occurrences(file.to_token_stream(), &name, &mut mentions);
    mentions.remove(&key(def.sig.ident.span().start()));
    if mentions.iter().all(|m| scan.calls.contains_key(m)) {
        Ok(scan.calls)
    } else {
        Err(format!(
            "`{name}` is referenced other than by direct calls in its own module (value, path, macro, shadowing binding, or child module)"
        ))
    }
}

/// Scan a module's item tree for opaque constructs whose expansion or external files may
/// reference private items of the module: out-of-line child modules (`mod name;`),
/// item-level macros (`syn::Item::Macro`), or any macro invocation outside the known std
/// pure-macro allowlist anywhere in the module.
#[derive(Default)]
struct OpaqueScopeScan {
    out_of_line_mod: bool,
    item_macro: bool,
    opaque_macro: Option<String>,
}

impl OpaqueScopeScan {
    fn check(items: &[syn::Item]) -> Result<(), String> {
        let mut scan = Self::default();
        for item in items {
            scan.visit_item(item);
        }
        if scan.out_of_line_mod {
            return Err(
                "module declares an out-of-line child module that may call the duplicate"
                    .to_owned(),
            );
        }
        if scan.item_macro {
            return Err(
                "module contains an item-level macro that may call the duplicate".to_owned(),
            );
        }
        if let Some(detail) = scan.opaque_macro {
            return Err(format!(
                "module contains an opaque macro invocation that may call the duplicate ({detail})"
            ));
        }
        Ok(())
    }
}

impl<'ast> Visit<'ast> for OpaqueScopeScan {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if node.content.is_none() {
            self.out_of_line_mod = true;
        }
        syn::visit::visit_item_mod(self, node);
    }

    fn visit_item_macro(&mut self, node: &'ast syn::ItemMacro) {
        self.item_macro = true;
        syn::visit::visit_item_macro(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if self.opaque_macro.is_none()
            && let Err(detail) =
                check_macro_path(&node.path).and_then(|()| check_macro_tokens(node.tokens.clone()))
        {
            self.opaque_macro = Some(detail);
        }
        syn::visit::visit_macro(self, node);
    }
}

/// Edits for redirecting a private duplicate's direct calls and deleting it.
#[derive(Debug)]
pub(super) struct PrivateInline {
    /// Byte spans of the duplicate's name at each direct call outside its own definition.
    pub call_sites: Vec<(usize, usize)>,
    /// Path written in place of the duplicate's name at each call site.
    pub target: String,
    /// Byte span removing the duplicate (attributes, doc comments, and its own lines).
    pub delete: (usize, usize),
}

/// Prove that private `dup` (in inline module `module` of `file`) is referenced only by
/// direct calls from its own module, and plan redirecting them to `canon`.
pub(super) fn plan_private_inline(
    src: &str,
    file: &syn::File,
    module: &[String],
    canon: &syn::ItemFn,
    dup: &syn::ItemFn,
) -> Result<PrivateInline, String> {
    if !matches!(dup.vis, syn::Visibility::Inherited) {
        return Err("duplicate is not private".to_owned());
    }
    let items = module_items(file, module)
        .ok_or_else(|| "enclosing module cannot be located uniquely".to_owned())?;
    OpaqueScopeScan::check(items)?;
    let calls = direct_calls_only(file, module, dup)?;
    let target = match direct_calls_only(file, module, canon) {
        Ok(_) => canon.sig.ident.to_string(),
        Err(_) => format!("self::{}", canon.sig.ident),
    };

    let start = fn_item_start_byte(src, &dup.attrs, &dup.vis, &dup.sig)?;
    let (_, end) = block_byte_span(src, &dup.block)?;
    let offset = |(line, column): SpanKey| {
        line_col_to_byte_offset(src, LineColumn { line, column })
            .ok_or_else(|| "unable to map call site offset".to_owned())
    };
    let mut call_sites = Vec::new();
    for (begin, finish) in calls {
        let (begin, finish) = (offset(begin)?, offset(finish)?);
        if !(start..end).contains(&begin) {
            call_sites.push((begin, finish));
        }
    }
    Ok(PrivateInline {
        call_sites,
        target,
        delete: deletion_span(src, start, end),
    })
}

/// Widen `[start, end)` to whole lines when the item is alone on them, and swallow one
/// following blank line so no double blank line remains.
fn deletion_span(src: &str, start: usize, end: usize) -> (usize, usize) {
    let line_start = src[..start].rfind('\n').map_or(0, |i| i + 1);
    if !src[line_start..start].trim().is_empty() {
        return (start, end);
    }
    let rest = &src[end..];
    let mut new_end = match rest.find('\n') {
        Some(i) if rest[..i].trim().is_empty() => end + i + 1,
        None if rest.trim().is_empty() => src.len(),
        _ => return (start, end),
    };
    if let Some(after) = src.get(new_end..)
        && let Some(i) = after.find('\n')
        && after[..i].trim().is_empty()
    {
        new_end += i + 1;
    }
    (line_start, new_end)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(symbol: &str, line: usize) -> CodeUnitRef {
        CodeUnitRef {
            repo: "r".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: crate::normalize::UnitKind::Function,
            symbol: symbol.to_owned(),
            start_line: line,
            end_line: line,
            line_count: 1,
            token_count: 0,
            blake3: String::new(),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role: Default::default(),
            visibility: Default::default(),
            package_name: None,
        }
    }

    #[test]
    fn module_fns_are_found_by_qualified_symbol_but_not_inside_fn_bodies() {
        let src = "fn a() {}\nmod inner {\n    fn a() {}\n}\nfn outer() {\n    fn a() {}\n}\n";
        let file = syn::parse_file(src).unwrap();
        assert!(find_module_fn(&file, &unit("a", 1)).is_some());
        let nested = find_module_fn(&file, &unit("inner::a", 3)).unwrap();
        assert_eq!(nested.module, vec!["inner".to_owned()]);
        assert!(find_module_fn(&file, &unit("outer::a", 6)).is_none());
        assert_eq!(
            module_items(&file, &["inner".to_owned()]).map(<[_]>::len),
            Some(1)
        );
    }

    #[test]
    fn method_pairs_require_one_inherent_impl_and_equal_receivers() {
        let src = "struct S;\nimpl S {\n    fn a(&self) {}\n    fn b(&self) {}\n    fn c(&mut self) {}\n}\ntrait T { fn x(&self); fn y(&self); }\nimpl T for S {\n    fn x(&self) {}\n    fn y(&self) {}\n}\nimpl S {\n    fn d(&self) {}\n}\n";
        let file = syn::parse_file(src).unwrap();
        let m = |sym: &str, line| find_impl_method(&file, &unit(sym, line)).unwrap();
        assert!(check_same_impl_pair(&m("S::a", 3), &m("S::b", 4)).is_ok());
        assert!(matches!(
            check_same_impl_pair(&m("S::a", 3), &m("S::c", 5)),
            Err(MethodRejection::Unsupported(_))
        ));
        assert!(matches!(
            check_same_impl_pair(&m("<S as T>::x", 9), &m("<S as T>::y", 10)),
            Err(MethodRejection::NotSameInherentImpl(_))
        ));
        assert!(matches!(
            check_same_impl_pair(&m("S::a", 3), &m("S::d", 13)),
            Err(MethodRejection::NotSameInherentImpl(_))
        ));
        assert_eq!(method_call_target(m("S::a", 3).method), "Self::a");
    }

    #[test]
    fn private_inline_requires_direct_calls_from_the_same_module() {
        let base =
            "fn a(x: u8) -> u8 { x }\nfn b(x: u8) -> u8 { x }\nfn user() -> u8 { b(1) + b(2) }\n";
        let plan = |src: &str| {
            let file = syn::parse_file(src).unwrap();
            let fns: Vec<&syn::ItemFn> = file
                .items
                .iter()
                .filter_map(|i| match i {
                    syn::Item::Fn(f) => Some(f),
                    _ => None,
                })
                .collect();
            plan_private_inline(src, &file, &[], fns[0], fns[1])
        };
        let ok = plan(base).unwrap();
        assert_eq!(ok.call_sites.len(), 2);
        assert_eq!(ok.target, "a");
        assert_eq!(&base[ok.delete.0..ok.delete.1], "fn b(x: u8) -> u8 { x }\n");

        for extra in [
            "fn value() { let f = b; }\n",
            "mod child { use super::*; fn g() -> u8 { b(3) } }\n",
            "mod ext;\n",
            "include!(\"extra.rs\");\n",
            "mod child { include!(\"child_extra.rs\"); }\n",
            "my_item_macro!();\n",
            "fn inc_expr() -> u8 { include!(\"expr.rs\") }\n",
            "fn inc_stmt() { std::include!(\"stmt.rs\"); }\n",
            "fn hidden_expr() -> u8 { crate::call_hidden!() }\n",
            "fn hidden_stmt() { crate::call_hidden!(); }\n",
            "fn hidden_nested() -> Vec<u8> { vec![crate::call_hidden!()] }\n",
            "fn hidden_type() -> my_ty!() { todo!() }\n",
            "fn hidden_pat(x: u8) -> u8 { match x { my_pat!() => 1, _ => 0 } }\n",
            "fn m() -> Vec<u8> { vec![b(1)] }\n",
            "fn sh() -> u8 { let b = |x: u8| x; b(1) }\n",
        ] {
            assert!(plan(&format!("{base}{extra}")).is_err(), "{extra}");
        }

        // Pure std macros that do not mention `b` remain allowed.
        let with_pure = format!("{base}fn pure_user() -> Vec<u8> {{ vec![1, 2] }}\n");
        assert!(plan(&with_pure).is_ok());

        // A shadowed canonical name is reached through `self::`.
        let shadow = format!("{base}fn s(a: u8) -> u8 {{ b(a) }}\n");
        assert_eq!(plan(&shadow).unwrap().target, "self::a");

        let public = base.replace("fn b(", "pub fn b(");
        assert!(plan(&public).is_err());
    }

    #[test]
    fn trivial_constant_return_methods_are_rejected_from_same_impl_delegation() {
        let src = r#"struct Gate;
impl Gate {
    pub fn verified(&self) -> bool { false }
    pub fn admitted(&self) -> bool { false }
    pub fn flag_a(&self) -> bool { true }
    pub fn flag_b(&self) -> bool { true }
    pub fn zero_a(&self) -> u64 { 0 }
    pub fn zero_b(&self) -> u64 { 0 }
    pub fn str_a(&self) -> &'static str { "none" }
    pub fn str_b(&self) -> &'static str { "none" }
    pub fn opt_a(&self) -> Option<u8> { None }
    pub fn opt_b(&self) -> Option<u8> { None }
    pub fn res_a(&self) -> Result<(), u8> { Ok(()) }
    pub fn res_b(&self) -> Result<(), u8> { Ok(()) }
    pub fn real_a(&self, x: u64) -> u64 { x.wrapping_mul(3).wrapping_add(1) }
    pub fn real_b(&self, y: u64) -> u64 { y.wrapping_mul(3).wrapping_add(1) }
}
"#;
        let file = syn::parse_file(src).unwrap();
        let m = |sym: &str, line| find_impl_method(&file, &unit(sym, line)).unwrap();

        for ((a, la), (b, lb)) in [
            (("Gate::verified", 3), ("Gate::admitted", 4)),
            (("Gate::flag_a", 5), ("Gate::flag_b", 6)),
            (("Gate::zero_a", 7), ("Gate::zero_b", 8)),
            (("Gate::str_a", 9), ("Gate::str_b", 10)),
            (("Gate::opt_a", 11), ("Gate::opt_b", 12)),
            (("Gate::res_a", 13), ("Gate::res_b", 14)),
        ] {
            assert!(
                matches!(
                    check_same_impl_pair(&m(a, la), &m(b, lb)),
                    Err(MethodRejection::Unsupported(ref msg)) if msg.contains("trivial constant")
                ),
                "expected trivial constant rejection for {a} / {b}"
            );
        }

        // Non-trivial computational methods remain eligible.
        assert!(check_same_impl_pair(&m("Gate::real_a", 15), &m("Gate::real_b", 16)).is_ok());
    }

    #[test]
    fn trivial_field_getters_and_body_token_counts_are_classified_independently_of_signature() {
        for getter in [
            "{ self.foo }",
            "{ *self.foo }",
            "{ &self.foo }",
            "{ &mut self.foo }",
            "{ return self.foo; }",
            "{ (self.foo) }",
        ] {
            let block: syn::Block = syn::parse_str(getter).unwrap();
            assert!(is_trivial_field_getter_block(&block), "{getter}");
            assert!(block_body_token_count(&block) <= 6, "{getter}");
        }
        let non_getter: syn::Block =
            syn::parse_str("{ self.depth == 0 && self.prefix.is_empty() }").unwrap();
        assert!(!is_trivial_field_getter_block(&non_getter));
        assert!(block_body_token_count(&non_getter) >= 10);
    }
}
