//! Lexical scope and item-path context shared by the scope-aware extractors.
//!
//! [`crate::normalize`] (whole-function units) and [`crate::blocks`] (sub-function
//! blocks) must agree exactly on how units are named, which units are test code,
//! which names a pattern binds, and where each binding is visible; otherwise a
//! block would be named or normalized differently from its enclosing unit. This
//! module is that single source of truth:
//!
//! - [`ItemPathContext`] / [`ItemPathHost`]: symbol qualification through inline
//!   modules, `impl`s, traits, and enclosing functions, plus `#[test]` /
//!   `#[cfg(test)]` context ([`has_test_attr`]).
//! - [`ConstScope`]: lexical stack of `const`/`static`/unit-struct items, which a
//!   bare identifier pattern names instead of binding.
//! - [`LexicalScopes`] / [`LexicalEnv`] / [`LexicalHost`]: the binding scope stack
//!   and the shared `walk_*` traversals of every binding construct.
//! - [`collect_pattern_bindings`]: the identifiers a pattern binds.

use std::collections::BTreeMap;

use proc_macro2::Ident;
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::visit::Visit;

// ---------------------------------------------------------------------------
// Test context
// ---------------------------------------------------------------------------

/// `true` if `attrs` mark an item as test-only: `#[test]`, `#[tokio::test]` (any
/// attribute whose last path segment is `test`), or [`has_cfg_test_attr`].
pub(crate) fn has_test_attr(attrs: &[syn::Attribute]) -> bool {
    has_cfg_test_attr(attrs)
        || attrs.iter().any(|attr| {
            attr.path()
                .segments
                .last()
                .is_some_and(|seg| seg.ident == "test")
        })
}

/// `true` if some `#[cfg(...)]` in `attrs` can only hold under `cfg(test)`.
pub(crate) fn has_cfg_test_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("cfg")
            && attr
                .parse_args::<syn::Meta>()
                .is_ok_and(|meta| cfg_pred_is_test(&meta))
    })
}

/// `true` if the `cfg` predicate `meta` implies `test`: `test`, an `all(..)` with a
/// test-implying member, or a non-empty `any(..)` whose members all imply it.
pub(crate) fn cfg_pred_is_test(meta: &syn::Meta) -> bool {
    match meta {
        syn::Meta::Path(p) => p.is_ident("test"),
        syn::Meta::List(list) => {
            let Ok(children) =
                list.parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
            else {
                return false;
            };
            if list.path.is_ident("all") {
                children.iter().any(cfg_pred_is_test)
            } else if list.path.is_ident("any") {
                !children.is_empty() && children.iter().all(cfg_pred_is_test)
            } else {
                false
            }
        }
        syn::Meta::NameValue(_) => false,
    }
}

// ---------------------------------------------------------------------------
// Item paths
// ---------------------------------------------------------------------------

/// Where the item walk currently is: the qualification prefix for unit symbols
/// and whether the surrounding items are test-only.
#[derive(Debug, Default)]
pub(crate) struct ItemPathContext {
    /// Inline module, enclosing function, and enclosing method segments.
    module_path: Vec<String>,
    /// Innermost `impl` prefix ([`impl_prefix`]) or trait name; methods are
    /// named `<prefix>::<method>`.
    current_impl: Option<String>,
    /// Number of enclosing test-only items.
    test_depth: usize,
}

/// Naming and test context of one function-like unit.
#[derive(Debug)]
pub(crate) struct FnSite {
    /// Segment the unit adds to the path of items nested in its body.
    pub(crate) segment: String,
    /// Fully qualified unit symbol.
    pub(crate) symbol: String,
    pub(crate) is_test: bool,
}

/// State to restore when an item frame ends.
struct Frame {
    pushed_segment: bool,
    prev_impl: Option<Option<String>>,
    is_test: bool,
}

impl ItemPathContext {
    /// `name` qualified by the enclosing module/function path.
    pub(crate) fn prefix(&self) -> String {
        self.module_path.join("::")
    }

    pub(crate) fn qualify(&self, name: &str) -> String {
        if self.module_path.is_empty() {
            name.to_owned()
        } else {
            format!("{}::{name}", self.module_path.join("::"))
        }
    }

    /// `inner` as a member of `outer` (`outer::inner`).
    pub(crate) fn nested(outer: &str, inner: &str) -> String {
        format!("{outer}::{inner}")
    }

    /// `true` inside a test-only item or if `attrs` mark the item test-only.
    pub(crate) fn is_test(&self, attrs: &[syn::Attribute]) -> bool {
        self.test_depth > 0 || has_test_attr(attrs)
    }

    /// Site of a free function `ident` with `attrs`.
    pub(crate) fn fn_site(&self, attrs: &[syn::Attribute], ident: &Ident) -> FnSite {
        self.site(attrs, ident.to_string())
    }

    /// Site of a method `ident` with `attrs` of the innermost `impl` or trait.
    pub(crate) fn method_site(&self, attrs: &[syn::Attribute], ident: &Ident) -> FnSite {
        let segment = match &self.current_impl {
            Some(owner) => Self::nested(owner, &ident.to_string()),
            None => ident.to_string(),
        };
        self.site(attrs, segment)
    }

    fn site(&self, attrs: &[syn::Attribute], segment: String) -> FnSite {
        FnSite {
            symbol: self.qualify(&segment),
            is_test: self.is_test(attrs),
            segment,
        }
    }

    fn enter(&mut self, segment: Option<String>, owner: Option<String>, is_test: bool) -> Frame {
        let pushed_segment = segment.map(|s| self.module_path.push(s)).is_some();
        let prev_impl = owner.map(|o| self.current_impl.replace(o));
        self.test_depth += usize::from(is_test);
        Frame {
            pushed_segment,
            prev_impl,
            is_test,
        }
    }

    fn leave(&mut self, frame: Frame) {
        self.test_depth -= usize::from(frame.is_test);
        if let Some(prev) = frame.prev_impl {
            self.current_impl = prev;
        }
        if frame.pushed_segment {
            self.module_path.pop();
        }
    }
}

/// Method-name prefix of `node`: `Ty` for an inherent `impl`, `<Ty as Trait>` (or
/// `<Ty as !Trait>`) for a trait `impl`.
pub(crate) fn impl_prefix(node: &syn::ItemImpl) -> String {
    let ty_name = compact_tokens(&node.self_ty);
    match &node.trait_ {
        Some((bang, trait_path, _)) => {
            let neg = if bang.is_some() { "!" } else { "" };
            format!("<{ty_name} as {neg}{}>", compact_tokens(trait_path))
        }
        None => ty_name,
    }
}

/// `node`'s tokens rendered without whitespace.
pub(crate) fn compact_tokens<T: ToTokens>(node: &T) -> String {
    node.to_token_stream().to_string().replace(' ', "")
}

/// A visitor that names units through an [`ItemPathContext`]. The `with_*`
/// helpers run `f` inside an item and restore the context afterwards.
pub(crate) trait ItemPathHost: Sized {
    fn item_path(&mut self) -> &mut ItemPathContext;

    fn with_item_frame(
        &mut self,
        segment: Option<String>,
        owner: Option<String>,
        is_test: bool,
        f: impl FnOnce(&mut Self),
    ) {
        let frame = self.item_path().enter(segment, owner, is_test);
        f(self);
        self.item_path().leave(frame);
    }

    /// Inside inline module `node`.
    fn with_mod(&mut self, node: &syn::ItemMod, f: impl FnOnce(&mut Self)) {
        let is_test = has_test_attr(&node.attrs);
        self.with_item_frame(Some(node.ident.to_string()), None, is_test, f);
    }

    /// Inside `impl` block `node`: methods are prefixed by [`impl_prefix`].
    fn with_impl(&mut self, node: &syn::ItemImpl, f: impl FnOnce(&mut Self)) {
        let is_test = has_test_attr(&node.attrs);
        self.with_item_frame(None, Some(impl_prefix(node)), is_test, f);
    }

    /// Inside trait `node`: default methods are prefixed by the trait name.
    fn with_trait(&mut self, node: &syn::ItemTrait, f: impl FnOnce(&mut Self)) {
        let is_test = has_test_attr(&node.attrs);
        self.with_item_frame(None, Some(node.ident.to_string()), is_test, f);
    }

    /// Inside the body of the function-like unit `site`.
    fn with_fn(&mut self, site: FnSite, f: impl FnOnce(&mut Self)) {
        self.with_item_frame(Some(site.segment), None, site.is_test, f);
    }
}

// ---------------------------------------------------------------------------
// Pattern-resolvable items
// ---------------------------------------------------------------------------

/// Items declared in one module or block that a bare identifier pattern names,
/// by name.
pub(crate) type ConstFrame = BTreeMap<String, Ident>;

/// `const` and `static` items and unit structs declared directly in `items`: a
/// bare identifier pattern naming one is a path pattern, not a binding.
pub(crate) fn collect_const_names<'a>(
    items: impl IntoIterator<Item = &'a syn::Item>,
) -> ConstFrame {
    items
        .into_iter()
        .filter_map(|item| match item {
            syn::Item::Const(c) => Some(&c.ident),
            syn::Item::Static(s) => Some(&s.ident),
            syn::Item::Struct(s) if matches!(s.fields, syn::Fields::Unit) => Some(&s.ident),
            _ => None,
        })
        .map(|ident| (ident.to_string(), ident.clone()))
        .collect()
}

/// [`collect_const_names`] of the items declared in a block's `stmts`.
pub(crate) fn collect_block_const_names(stmts: &[syn::Stmt]) -> ConstFrame {
    collect_const_names(stmts.iter().filter_map(|stmt| match stmt {
        syn::Stmt::Item(item) => Some(item),
        _ => None,
    }))
}

/// [`collect_const_names`] of inline module `node`'s items.
pub(crate) fn collect_mod_const_names(node: &syn::ItemMod) -> ConstFrame {
    collect_const_names(node.content.iter().flat_map(|(_, items)| items.iter()))
}

/// Lexical stack of [`ConstFrame`]s (file, modules, blocks). Unlike bindings,
/// these items stay visible inside nested items.
#[derive(Debug, Clone, Default)]
pub(crate) struct ConstScope {
    frames: Vec<ConstFrame>,
}

impl ConstScope {
    pub(crate) fn new(root: ConstFrame) -> Self {
        Self { frames: vec![root] }
    }

    pub(crate) fn push(&mut self, frame: ConstFrame) {
        self.frames.push(frame);
    }

    pub(crate) fn pop(&mut self) {
        self.frames.pop();
    }

    pub(crate) fn contains(&self, name: &str) -> bool {
        self.frames.iter().any(|frame| frame.contains_key(name))
    }

    /// Every visible item by name; an inner declaration hides an outer one.
    pub(crate) fn visible(&self) -> BTreeMap<&String, &Ident> {
        self.frames.iter().flatten().collect()
    }
}

// ---------------------------------------------------------------------------
// Bindings
// ---------------------------------------------------------------------------

/// Deterministic lexical stack of binding scopes, each mapping a bound name to
/// the host's binding value `V`.
#[derive(Debug, Clone)]
pub(crate) struct LexicalScopes<V> {
    frames: Vec<BTreeMap<String, V>>,
}

impl<V> Default for LexicalScopes<V> {
    fn default() -> Self {
        Self { frames: Vec::new() }
    }
}

impl<V> LexicalScopes<V> {
    pub(crate) fn push(&mut self) {
        self.frames.push(BTreeMap::new());
    }

    pub(crate) fn pop(&mut self) {
        self.frames.pop();
    }

    /// Bind every name of `pending` in the innermost scope (opening one if none
    /// is open), shadowing earlier bindings of the same name.
    pub(crate) fn insert_all(&mut self, pending: BTreeMap<String, V>) {
        match self.frames.last_mut() {
            Some(top) => top.extend(pending),
            None => self.frames.push(pending),
        }
    }

    /// Innermost binding of `name`.
    pub(crate) fn lookup(&self, name: &str) -> Option<&V> {
        self.frames.iter().rev().find_map(|frame| frame.get(name))
    }

    /// Every visible binding by name; an inner binding shadows an outer one.
    pub(crate) fn visible(&self) -> BTreeMap<&String, &V> {
        self.frames.iter().flatten().collect()
    }
}

/// Binding scopes plus the pattern-resolvable items visible beside them.
#[derive(Debug, Clone, Default)]
pub(crate) struct LexicalEnv<V> {
    pub(crate) scopes: LexicalScopes<V>,
    pub(crate) consts: ConstScope,
}

impl<V> LexicalEnv<V> {
    pub(crate) fn new(consts: ConstScope) -> Self {
        Self {
            scopes: LexicalScopes::default(),
            consts,
        }
    }

    /// `true` if a bare identifier pattern `name` names a visible item rather
    /// than introducing a binding (a binding of the same name hides the item).
    pub(crate) fn names_const_item(&self, name: &str) -> bool {
        self.scopes.lookup(name).is_none() && self.consts.contains(name)
    }

    /// The bindings `pat` introduces in this environment, in pattern order.
    pub(crate) fn pattern_bindings<'p>(&self, pat: &'p syn::Pat) -> Vec<PatBinding<'p>> {
        let mut out = Vec::new();
        collect_pattern_bindings(pat, &|name| self.names_const_item(name), &mut out);
        out
    }
}

/// One identifier a pattern binds.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PatBinding<'p> {
    pub(crate) ident: &'p Ident,
    /// Struct field shorthand (`Foo { x }`): the identifier is also the field name.
    pub(crate) shorthand: bool,
}

/// Append the identifiers `pat` binds to `out` in source order (an or-pattern
/// lists a name once per alternative). `names_const(name)` reports whether a bare
/// identifier pattern names a visible `const`/`static`/unit-struct item: such a
/// pattern is a path, not a binding. `ref`, `mut`, and `@` forms always bind, and
/// uppercase identifiers never do outside a struct shorthand.
pub(crate) fn collect_pattern_bindings<'p>(
    pat: &'p syn::Pat,
    names_const: &impl Fn(&str) -> bool,
    out: &mut Vec<PatBinding<'p>>,
) {
    match pat {
        syn::Pat::Ident(pi) => {
            let bare = pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none();
            let name = pi.ident.to_string();
            if is_binding_name(&name) && !(bare && names_const(&name)) {
                out.push(PatBinding {
                    ident: &pi.ident,
                    shorthand: false,
                });
            }
            if let Some((_, sub)) = &pi.subpat {
                collect_pattern_bindings(sub, names_const, out);
            }
        }
        syn::Pat::Struct(ps) => {
            for field in &ps.fields {
                if field.colon_token.is_none()
                    && let syn::Pat::Ident(pi) = &*field.pat
                    && !names_const(&pi.ident.to_string())
                {
                    out.push(PatBinding {
                        ident: &pi.ident,
                        shorthand: true,
                    });
                } else {
                    collect_pattern_bindings(&field.pat, names_const, out);
                }
            }
        }
        syn::Pat::TupleStruct(p) => collect_all(&p.elems, names_const, out),
        syn::Pat::Tuple(p) => collect_all(&p.elems, names_const, out),
        syn::Pat::Slice(p) => collect_all(&p.elems, names_const, out),
        syn::Pat::Or(p) => collect_all(&p.cases, names_const, out),
        syn::Pat::Paren(p) => collect_pattern_bindings(&p.pat, names_const, out),
        syn::Pat::Reference(p) => collect_pattern_bindings(&p.pat, names_const, out),
        syn::Pat::Type(p) => collect_pattern_bindings(&p.pat, names_const, out),
        // Literals, ranges, paths, wildcards, rest, macros: no bindings.
        _ => {}
    }
}

fn collect_all<'p>(
    pats: impl IntoIterator<Item = &'p syn::Pat>,
    names_const: &impl Fn(&str) -> bool,
    out: &mut Vec<PatBinding<'p>>,
) {
    pats.into_iter()
        .for_each(|p| collect_pattern_bindings(p, names_const, out));
}

fn is_binding_name(name: &str) -> bool {
    name.chars()
        .next()
        .is_some_and(|c| c.is_lowercase() || c == '_')
}

/// A visitor tracking bindings in a [`LexicalEnv`]. `bind_pattern` decides what a
/// binding maps to; the `walk_*` functions give every binding construct its Rust
/// scoping.
pub(crate) trait LexicalHost: Sized {
    type Binding;

    fn env(&mut self) -> &mut LexicalEnv<Self::Binding>;

    /// Bind every name `pat` introduces into the innermost scope.
    fn bind_pattern(&mut self, pat: &syn::Pat);

    /// Run `f` in a fresh innermost binding scope.
    fn with_scope(&mut self, f: impl FnOnce(&mut Self)) {
        self.env().scopes.push();
        f(self);
        self.env().scopes.pop();
    }

    /// Run `f` with `frame`'s items visible to patterns.
    fn with_consts(&mut self, frame: ConstFrame, f: impl FnOnce(&mut Self)) {
        self.env().consts.push(frame);
        f(self);
        self.env().consts.pop();
    }
}

/// A block: its items are visible to patterns, its `let`s end with it.
pub(crate) fn walk_block<'ast, V: LexicalHost + Visit<'ast>>(v: &mut V, node: &'ast syn::Block) {
    v.with_consts(collect_block_const_names(&node.stmts), |v| {
        v.with_scope(|v| node.stmts.iter().for_each(|s| v.visit_stmt(s)));
    });
}

/// `let`: the initializer and `else` see the bindings in scope *before* it.
pub(crate) fn walk_local<'ast, V: LexicalHost + Visit<'ast>>(v: &mut V, node: &'ast syn::Local) {
    if let Some(init) = &node.init {
        v.visit_expr(&init.expr);
        if let Some((_, diverge)) = &init.diverge {
            v.visit_expr(diverge);
        }
    }
    v.bind_pattern(&node.pat);
}

pub(crate) fn walk_expr_closure<'ast, V: LexicalHost + Visit<'ast>>(
    v: &mut V,
    node: &'ast syn::ExprClosure,
) {
    v.with_scope(|v| {
        node.inputs.iter().for_each(|p| v.bind_pattern(p));
        v.visit_expr(&node.body);
    });
}

pub(crate) fn walk_expr_for_loop<'ast, V: LexicalHost + Visit<'ast>>(
    v: &mut V,
    node: &'ast syn::ExprForLoop,
) {
    v.visit_expr(&node.expr);
    v.with_scope(|v| {
        v.bind_pattern(&node.pat);
        v.visit_block(&node.body);
    });
}

/// `if let` bindings are visible in the then-branch only.
pub(crate) fn walk_expr_if<'ast, V: LexicalHost + Visit<'ast>>(v: &mut V, node: &'ast syn::ExprIf) {
    v.with_scope(|v| {
        v.visit_expr(&node.cond);
        v.visit_block(&node.then_branch);
    });
    if let Some((_, else_branch)) = &node.else_branch {
        v.visit_expr(else_branch);
    }
}

pub(crate) fn walk_expr_while<'ast, V: LexicalHost + Visit<'ast>>(
    v: &mut V,
    node: &'ast syn::ExprWhile,
) {
    v.with_scope(|v| {
        v.visit_expr(&node.cond);
        v.visit_block(&node.body);
    });
}

/// `let` expression (in `if`/`while` conditions and `&&` chains).
pub(crate) fn walk_expr_let<'ast, V: LexicalHost + Visit<'ast>>(
    v: &mut V,
    node: &'ast syn::ExprLet,
) {
    v.visit_expr(&node.expr);
    v.bind_pattern(&node.pat);
}

/// Each arm's bindings are visible in its guard and body.
pub(crate) fn walk_expr_match<'ast, V: LexicalHost + Visit<'ast>>(
    v: &mut V,
    node: &'ast syn::ExprMatch,
) {
    v.visit_expr(&node.expr);
    for arm in &node.arms {
        v.with_scope(|v| {
            v.bind_pattern(&arm.pat);
            if let Some((_, guard)) = &arm.guard {
                v.visit_expr(guard);
            }
            v.visit_expr(&arm.body);
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn attrs_of(src: &str) -> Vec<syn::Attribute> {
        let item: syn::ItemFn = syn::parse_str(src).expect("fn parses");
        item.attrs
    }

    /// Records every unit's site the way the extractors walk items.
    #[derive(Default)]
    struct SiteRecorder {
        ctx: ItemPathContext,
        sites: Vec<(String, bool)>,
    }

    impl ItemPathHost for SiteRecorder {
        fn item_path(&mut self) -> &mut ItemPathContext {
            &mut self.ctx
        }
    }

    impl SiteRecorder {
        fn record(&mut self, site: FnSite, f: impl FnOnce(&mut Self)) {
            self.sites.push((site.symbol.clone(), site.is_test));
            self.with_fn(site, f);
        }
    }

    impl<'ast> Visit<'ast> for SiteRecorder {
        fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
            self.with_mod(node, |v| syn::visit::visit_item_mod(v, node));
        }
        fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
            self.with_impl(node, |v| syn::visit::visit_item_impl(v, node));
        }
        fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
            self.with_trait(node, |v| syn::visit::visit_item_trait(v, node));
        }
        fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
            let site = self.ctx.fn_site(&node.attrs, &node.sig.ident);
            self.record(site, |v| syn::visit::visit_item_fn(v, node));
        }
        fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
            let site = self.ctx.method_site(&node.attrs, &node.sig.ident);
            self.record(site, |v| syn::visit::visit_impl_item_fn(v, node));
        }
        fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
            let site = self.ctx.method_site(&node.attrs, &node.sig.ident);
            self.record(site, |v| syn::visit::visit_trait_item_fn(v, node));
        }
    }

    #[test]
    fn item_path_context_qualifies_modules_impls_traits_nested_fns_and_tests() {
        let file = syn::parse_file(
            r#"
            fn top() { fn inner() {} }
            mod m {
                struct S;
                impl S { fn new() -> Self { fn helper() {} S } }
                impl Clone for S { fn clone(&self) -> Self { S } }
                impl !Send for S {}
                trait T { fn t(&self) { struct L; impl L { fn l() {} } } }
            }
            #[cfg(all(test, unix))]
            mod tests { fn util() {} }
            #[test]
            fn case() { fn nested_in_test() {} }
            #[cfg(not(test))]
            fn prod() {}
            "#,
        )
        .expect("parses");
        let mut rec = SiteRecorder::default();
        rec.visit_file(&file);
        let expected: Vec<(String, bool)> = [
            ("top", false),
            ("top::inner", false),
            ("m::S::new", false),
            ("m::S::new::helper", false),
            ("m::<S as Clone>::clone", false),
            ("m::T::t", false),
            ("m::T::t::L::l", false),
            ("tests::util", true),
            ("case", true),
            ("case::nested_in_test", true),
            ("prod", false),
        ]
        .into_iter()
        .map(|(s, t)| (s.to_owned(), t))
        .collect();
        assert_eq!(rec.sites, expected);
        // Every frame was restored.
        assert!(rec.ctx.module_path.is_empty());
        assert!(rec.ctx.current_impl.is_none());
        assert_eq!(rec.ctx.test_depth, 0);
    }

    #[test]
    fn impl_prefix_renders_inherent_trait_and_negative_impls() {
        let prefix =
            |src: &str| impl_prefix(&syn::parse_str::<syn::ItemImpl>(src).expect("impl parses"));
        assert_eq!(prefix("impl Foo<u8> {}"), "Foo<u8>");
        assert_eq!(
            prefix("impl<T> std::fmt::Debug for Bar<T> {}"),
            "<Bar<T> as std::fmt::Debug>"
        );
        assert_eq!(prefix("impl !Send for Baz {}"), "<Baz as !Send>");
        assert_eq!(ItemPathContext::nested("Foo", "run"), "Foo::run");
    }

    #[test]
    fn cfg_predicates_detect_test_only_items() {
        assert!(has_test_attr(&attrs_of(
            "#[cfg(all(test, unix))] fn f() {}"
        )));
        assert!(has_test_attr(&attrs_of(
            "#[cfg(any(test, test))] fn f() {}"
        )));
        assert!(!has_test_attr(&attrs_of(
            "#[cfg(any(test, unix))] fn f() {}"
        )));
        assert!(!has_test_attr(&attrs_of("#[cfg(not(test))] fn f() {}")));
        assert!(!has_test_attr(&attrs_of(
            "#[cfg(feature = \"test\")] fn f() {}"
        )));
        assert!(!has_test_attr(&attrs_of("#[cfg(any())] fn f() {}")));
        assert!(has_test_attr(&attrs_of("#[tokio::test] fn f() {}")));
        assert!(!has_cfg_test_attr(&attrs_of("#[test] fn f() {}")));
        assert!(has_cfg_test_attr(&attrs_of(
            "#[inline] #[cfg(test)] fn f() {}"
        )));
    }

    fn bindings(pat_src: &str, consts: &[&str]) -> Vec<(String, bool)> {
        let pat =
            syn::parse::Parser::parse_str(syn::Pat::parse_multi, pat_src).expect("pattern parses");
        let consts: BTreeSet<&str> = consts.iter().copied().collect();
        let mut out = Vec::new();
        collect_pattern_bindings(&pat, &|name| consts.contains(name), &mut out);
        out.iter()
            .map(|b| (b.ident.to_string(), b.shorthand))
            .collect()
    }

    fn names(list: &[(&str, bool)]) -> Vec<(String, bool)> {
        list.iter().map(|&(n, s)| (n.to_owned(), s)).collect()
    }

    #[test]
    fn pattern_bindings_skip_visible_consts_but_not_ref_mut_or_at_forms() {
        assert_eq!(bindings("one", &["one"]), names(&[]));
        assert_eq!(bindings("one", &[]), names(&[("one", false)]));
        assert_eq!(bindings("ref one", &["one"]), names(&[("one", false)]));
        assert_eq!(bindings("mut one", &["one"]), names(&[("one", false)]));
        assert_eq!(
            bindings("one @ Some(x)", &["one"]),
            names(&[("one", false), ("x", false)])
        );
        assert_eq!(bindings("Some(lim)", &["lim"]), names(&[]));
        assert_eq!(bindings("Unit", &[]), names(&[]));
    }

    #[test]
    fn pattern_bindings_cover_nested_or_struct_slice_and_typed_forms() {
        assert_eq!(
            bindings("Some(a) | b @ None", &[]),
            names(&[("a", false), ("b", false)])
        );
        assert_eq!(
            bindings("A(x) | B(x)", &[]),
            names(&[("x", false), ("x", false)])
        );
        assert_eq!(
            bindings("Foo { x, y: (ref z, _), one, .. }", &["one"]),
            names(&[("x", true), ("z", false)])
        );
        assert_eq!(bindings("Foo { ref x }", &[]), names(&[("x", true)]));
        assert_eq!(
            bindings("[first, .., last]", &[]),
            names(&[("first", false), ("last", false)])
        );
        assert_eq!(
            bindings("&(a, (b))", &[]),
            names(&[("a", false), ("b", false)])
        );
        assert_eq!(bindings("1..=9 | _", &[]), names(&[]));
    }

    #[test]
    fn lexical_scopes_shadow_and_restore_visibility() {
        let mut scopes: LexicalScopes<u32> = LexicalScopes::default();
        scopes.insert_all(BTreeMap::from([("x".to_owned(), 0)]));
        scopes.push();
        scopes.insert_all(BTreeMap::from([("x".to_owned(), 1), ("y".to_owned(), 2)]));
        assert_eq!(scopes.lookup("x"), Some(&1));
        let visible: Vec<(&String, &u32)> = scopes.visible().into_iter().collect();
        assert_eq!(visible, [(&"x".to_owned(), &1), (&"y".to_owned(), &2)]);
        // Re-binding in the same scope shadows too.
        scopes.insert_all(BTreeMap::from([("y".to_owned(), 3)]));
        assert_eq!(scopes.lookup("y"), Some(&3));
        scopes.pop();
        assert_eq!(scopes.lookup("x"), Some(&0));
        assert_eq!(scopes.lookup("y"), None);
    }

    #[test]
    fn local_bindings_hide_const_items_from_patterns() {
        let file = syn::parse_file(
            "const one: u8 = 1; static two: u8 = 2; struct Three; struct Four(u8);",
        )
        .expect("parses");
        let consts = collect_const_names(&file.items);
        assert_eq!(consts.keys().collect::<Vec<_>>(), ["Three", "one", "two"]);
        let mut env: LexicalEnv<()> = LexicalEnv::new(ConstScope::new(consts));
        assert!(env.names_const_item("one"));
        env.scopes
            .insert_all(BTreeMap::from([("one".to_owned(), ())]));
        assert!(!env.names_const_item("one"));
        let pat =
            syn::parse::Parser::parse_str(syn::Pat::parse_single, "(one, two)").expect("parses");
        let bound: Vec<String> = env
            .pattern_bindings(&pat)
            .iter()
            .map(|b| b.ident.to_string())
            .collect();
        assert_eq!(bound, ["one"]);

        let block: syn::Block =
            syn::parse_str("{ const inner: u8 = 3; fn f() {} let x = 1; }").expect("parses");
        env.consts.push(collect_block_const_names(&block.stmts));
        assert!(env.names_const_item("inner"));
        env.consts.pop();
        assert!(!env.names_const_item("inner"));
    }
}
