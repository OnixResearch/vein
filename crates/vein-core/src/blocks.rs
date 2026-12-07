//! Sub-function AST block hashing.
//!
//! Whole-function Jaccard misses a large `for`/`match`/`if` block copy-pasted into
//! two otherwise unrelated functions. [`extract_sub_blocks`] emits every
//! significant inner block of a function, impl method, or trait default method as
//! its own [`UnitKind::Block`] unit, and [`filter_redundant_block_matches`] drops
//! block matches already explained by a match of their enclosing units.
//!
//! Normalization reuses the scope-aware resolver of [`crate::normalize`]: each
//! block is re-hosted in a synthetic function whose parameters are exactly the
//! enclosing bindings visible at the block, so free variables, block-local
//! bindings, shadowing, constant patterns, and `$SELF_FN` recursion resolve as in
//! a whole-function unit. Binding names are then renumbered `$b0`, `$b1`, ... by
//! first appearance inside the block, so the hash is independent of how many
//! bindings the enclosing function declared before the block.

use std::collections::BTreeMap;

use proc_macro2::{Ident, TokenStream, TokenTree};
use quote::{ToTokens, quote};
use syn::visit::Visit;

use crate::index::{CloneMatch, CodeUnitRef};
use crate::normalize::{ExtractedUnit, UnitKind, attrs_mark_test, extract_syn_file, hash_tokens};

/// Extract every inner `{}` block, `match`, `for`, `while`, `loop`, and `if`
/// expression of each function-like unit in `file` whose normalized token count is
/// at least `min_block_tokens`, as [`UnitKind::Block`] units named
/// `<enclosing_symbol>#<block_kind>@L<start>-L<end>`.
///
/// An expression forming the entire function body is skipped: it would only
/// duplicate the function unit. Units are returned in source pre-order.
pub fn extract_sub_blocks(file: &syn::File, min_block_tokens: usize) -> Vec<ExtractedUnit> {
    let mut walker = BlockWalker {
        min_block_tokens,
        path: Vec::new(),
        current_impl: None,
        current_trait: None,
        in_test_cfg: 0,
        item_consts: vec![pattern_item_idents(&file.items)],
        scopes: Vec::new(),
        enclosing: None,
        units: Vec::new(),
    };
    walker.visit_file(file);
    walker.units
}

/// Drop [`UnitKind::Block`] matches whose two sides lie inside the two sides of
/// another `Function`, `Method`, or (strictly larger) `Block` match between the
/// same pair of `(repo, path)` files. The remaining matches keep their order.
pub fn filter_redundant_block_matches(matches: Vec<CloneMatch>) -> Vec<CloneMatch> {
    let mut by_files: BTreeMap<FilePair<'_>, Vec<usize>> = BTreeMap::new();
    for (idx, m) in matches.iter().enumerate() {
        if matches!(
            m.kind,
            UnitKind::Function | UnitKind::Method | UnitKind::Block
        ) {
            by_files.entry(file_pair(m)).or_default().push(idx);
        }
    }
    let redundant: Vec<bool> = matches
        .iter()
        .enumerate()
        .map(|(idx, inner)| {
            inner.kind == UnitKind::Block
                && by_files.get(&file_pair(inner)).is_some_and(|outers| {
                    outers
                        .iter()
                        .any(|&o| o != idx && encloses(&matches[o], inner))
                })
        })
        .collect();
    matches
        .into_iter()
        .zip(redundant)
        .filter_map(|(m, drop)| (!drop).then_some(m))
        .collect()
}

type FileKey<'a> = (&'a str, &'a str);
type FilePair<'a> = (FileKey<'a>, FileKey<'a>);

/// Unordered pair of the two files a match spans.
fn file_pair(m: &CloneMatch) -> FilePair<'_> {
    let a = (m.left.repo.as_str(), m.left.path.as_str());
    let b = (m.right.repo.as_str(), m.right.path.as_str());
    if a <= b { (a, b) } else { (b, a) }
}

/// `true` if `outer`'s two sides contain `inner`'s two sides (in either
/// orientation). A `Block` container must be strictly larger on at least one side
/// so two blocks never suppress each other.
fn encloses(outer: &CloneMatch, inner: &CloneMatch) -> bool {
    let fits = |a: &CodeUnitRef, b: &CodeUnitRef, c: &CodeUnitRef, d: &CodeUnitRef| {
        contains(a, b)
            && contains(c, d)
            && (outer.kind != UnitKind::Block || !(same_range(a, b) && same_range(c, d)))
    };
    fits(&outer.left, &inner.left, &outer.right, &inner.right)
        || fits(&outer.left, &inner.right, &outer.right, &inner.left)
}

fn contains(outer: &CodeUnitRef, inner: &CodeUnitRef) -> bool {
    outer.repo == inner.repo
        && outer.path == inner.path
        && outer.start_line <= inner.start_line
        && inner.end_line <= outer.end_line
}

fn same_range(a: &CodeUnitRef, b: &CodeUnitRef) -> bool {
    a.start_line == b.start_line && a.end_line == b.end_line
}

// ---------------------------------------------------------------------------
// Walker
// ---------------------------------------------------------------------------

/// The function-like unit whose body is being walked.
struct Enclosing<'ast> {
    symbol: String,
    ident: Ident,
    is_test: bool,
    /// The expression forming the whole body, if any (never extracted).
    sole: Option<&'ast syn::Expr>,
}

/// Mirrors the scoping of the `normalize` resolver to know which enclosing
/// bindings are visible at each candidate block, and the qualification of the
/// `normalize` file visitor to name the enclosing unit identically.
struct BlockWalker<'ast> {
    min_block_tokens: usize,
    path: Vec<String>,
    current_impl: Option<String>,
    current_trait: Option<String>,
    in_test_cfg: usize,
    /// Lexical stack of item names a bare identifier pattern resolves to.
    item_consts: Vec<BTreeMap<String, Ident>>,
    /// Lexical stack of visible bindings, by name, with their declaring ident.
    scopes: Vec<BTreeMap<String, Ident>>,
    enclosing: Option<Enclosing<'ast>>,
    units: Vec<ExtractedUnit>,
}

impl<'ast> BlockWalker<'ast> {
    fn qualify(&self, name: &str) -> String {
        if self.path.is_empty() {
            name.to_owned()
        } else {
            format!("{}::{name}", self.path.join("::"))
        }
    }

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

    fn with_scope(&mut self, f: impl FnOnce(&mut Self)) {
        self.scopes.push(BTreeMap::new());
        f(self);
        self.scopes.pop();
    }

    /// Walk `body` as the enclosing unit `symbol`, isolated from outer bindings.
    fn enter_fn(
        &mut self,
        symbol: String,
        segment: String,
        is_test: bool,
        sig: &'ast syn::Signature,
        body: &'ast syn::Block,
    ) {
        let enclosing = Enclosing {
            symbol,
            ident: sig.ident.clone(),
            is_test,
            sole: sole_expr(body),
        };
        let saved_scopes = std::mem::take(&mut self.scopes);
        let prev = self.enclosing.replace(enclosing);
        self.nested(Some(segment), is_test, |w| {
            w.with_scope(|w| {
                for input in &sig.inputs {
                    if let syn::FnArg::Typed(pt) = input {
                        w.bind_pattern(&pt.pat);
                    }
                }
                w.visit_block(body);
            });
        });
        self.enclosing = prev;
        self.scopes = saved_scopes;
    }

    fn lookup(&self, name: &str) -> bool {
        self.scopes.iter().any(|scope| scope.contains_key(name))
    }

    fn names_pattern_item(&self, name: &str) -> bool {
        !self.lookup(name) && self.item_consts.iter().any(|set| set.contains_key(name))
    }

    fn bind_pattern(&mut self, pat: &syn::Pat) {
        let mut pending = BTreeMap::new();
        self.collect_bindings(pat, &mut pending);
        match self.scopes.last_mut() {
            Some(top) => top.extend(pending),
            None => self.scopes.push(pending),
        }
    }

    fn collect_bindings(&self, pat: &syn::Pat, pending: &mut BTreeMap<String, Ident>) {
        match pat {
            syn::Pat::Ident(pi) => {
                let bare = pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none();
                let name = pi.ident.to_string();
                if is_binding_name(&name) && !(bare && self.names_pattern_item(&name)) {
                    pending.entry(name).or_insert_with(|| pi.ident.clone());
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
                        pending
                            .entry(pi.ident.to_string())
                            .or_insert_with(|| pi.ident.clone());
                    } else {
                        self.collect_bindings(&field.pat, pending);
                    }
                }
            }
            syn::Pat::TupleStruct(p) => p
                .elems
                .iter()
                .for_each(|e| self.collect_bindings(e, pending)),
            syn::Pat::Tuple(p) => p
                .elems
                .iter()
                .for_each(|e| self.collect_bindings(e, pending)),
            syn::Pat::Slice(p) => p
                .elems
                .iter()
                .for_each(|e| self.collect_bindings(e, pending)),
            syn::Pat::Or(p) => p
                .cases
                .iter()
                .for_each(|e| self.collect_bindings(e, pending)),
            syn::Pat::Paren(p) => self.collect_bindings(&p.pat, pending),
            syn::Pat::Reference(p) => self.collect_bindings(&p.pat, pending),
            syn::Pat::Type(p) => self.collect_bindings(&p.pat, pending),
            _ => {}
        }
    }

    /// Record `expr` as a block unit if it is a significant inner block.
    fn consider(&mut self, expr: &'ast syn::Expr) {
        let Some(kind) = block_kind(expr) else {
            return;
        };
        let Some(enclosing) = &self.enclosing else {
            return;
        };
        if enclosing.sole.is_some_and(|sole| std::ptr::eq(sole, expr)) {
            return;
        }
        let Some((start_line, end_line)) = line_range(expr.to_token_stream()) else {
            return;
        };
        let Some((strict_tokens, literal_tokens)) = self.normalize_block(&enclosing.ident, expr)
        else {
            return;
        };
        if literal_tokens.len() < self.min_block_tokens {
            return;
        }
        let strict_blake3 = hash_tokens(&strict_tokens);
        let literal_blake3 = hash_tokens(&literal_tokens);
        self.units.push(ExtractedUnit {
            kind: UnitKind::Block,
            symbol_name: format!("{}#{kind}@L{start_line}-L{end_line}", enclosing.symbol),
            start_line,
            end_line,
            line_count: end_line - start_line + 1,
            normalized_tokens: literal_tokens,
            blake3_hex: literal_blake3.clone(),
            strict_tokens,
            strict_blake3,
            literal_blake3,
            is_test: enclosing.is_test,
        });
    }

    /// Normalize `expr` by hosting it in a synthetic `fn <enclosing>(<visible
    /// bindings>: _) { <expr> }` (preceded by the visible pattern-resolvable
    /// items) and running the `normalize` extractor on it. Returns the strict and
    /// literal-abstracted body token streams with bindings renumbered.
    fn normalize_block(
        &self,
        fn_ident: &Ident,
        expr: &syn::Expr,
    ) -> Option<(Vec<String>, Vec<String>)> {
        let visible: BTreeMap<&String, &Ident> = self.scopes.iter().flatten().collect();
        let params = visible.values();
        let consts: BTreeMap<&String, &Ident> = self
            .item_consts
            .iter()
            .flatten()
            .filter(|(name, _)| !visible.contains_key(name))
            .collect();
        let const_items = consts.values().map(|id| quote! { const #id: () = (); });
        let host = quote! {
            #(#const_items)*
            fn #fn_ident(#(#params: _),*) { #expr }
        };
        let file: syn::File = syn::parse2(host).ok()?;
        let unit = extract_syn_file(&file, 0, 0, usize::MAX)
            .units
            .into_iter()
            .find(|u| u.kind == UnitKind::Function)?;
        let strict = fn_body(&unit.strict_tokens)?;
        let literal = fn_body(&unit.normalized_tokens)?;
        let mut renames = BTreeMap::new();
        let strict = renumber(strict, &mut renames);
        let literal = renumber(literal, &mut renames);
        Some((strict, literal))
    }
}

impl<'ast> Visit<'ast> for BlockWalker<'ast> {
    fn visit_item(&mut self, node: &'ast syn::Item) {
        // Items never see enclosing locals and are not part of the enclosing unit.
        let saved_scopes = std::mem::take(&mut self.scopes);
        let prev = self.enclosing.take();
        syn::visit::visit_item(self, node);
        self.enclosing = prev;
        self.scopes = saved_scopes;
    }

    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        let is_test = attrs_mark_test(&node.attrs);
        let items = node.content.iter().flat_map(|(_, items)| items.iter());
        self.item_consts.push(pattern_item_idents(items));
        self.nested(Some(node.ident.to_string()), is_test, |w| {
            syn::visit::visit_item_mod(w, node);
        });
        self.item_consts.pop();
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
        self.nested(None, is_test, |w| syn::visit::visit_item_impl(w, node));
        self.current_impl = prev;
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        let prev = self.current_trait.replace(node.ident.to_string());
        let is_test = attrs_mark_test(&node.attrs);
        self.nested(None, is_test, |w| syn::visit::visit_item_trait(w, node));
        self.current_trait = prev;
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        let is_test = self.is_test_context(&node.attrs);
        let name = node.sig.ident.to_string();
        let symbol = self.qualify(&name);
        self.enter_fn(symbol, name, is_test, &node.sig, &node.block);
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        let is_test = self.is_test_context(&node.attrs);
        let method = match &self.current_impl {
            Some(ty) => format!("{ty}::{}", node.sig.ident),
            None => node.sig.ident.to_string(),
        };
        let symbol = self.qualify(&method);
        self.enter_fn(symbol, method, is_test, &node.sig, &node.block);
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        let Some(body) = &node.default else {
            return;
        };
        let is_test = self.is_test_context(&node.attrs);
        let method = match &self.current_trait {
            Some(tr) => format!("{tr}::{}", node.sig.ident),
            None => node.sig.ident.to_string(),
        };
        let symbol = self.qualify(&method);
        self.enter_fn(symbol, method, is_test, &node.sig, body);
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.item_consts
            .push(pattern_item_idents(block_items(node)));
        self.with_scope(|w| node.stmts.iter().for_each(|s| w.visit_stmt(s)));
        self.item_consts.pop();
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.bind_pattern(&node.pat);
    }

    fn visit_expr(&mut self, node: &'ast syn::Expr) {
        self.consider(node);
        syn::visit::visit_expr(self, node);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.with_scope(|w| {
            node.inputs.iter().for_each(|p| w.bind_pattern(p));
            w.visit_expr(&node.body);
        });
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.with_scope(|w| {
            w.bind_pattern(&node.pat);
            w.visit_block(&node.body);
        });
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        self.with_scope(|w| {
            w.visit_expr(&node.cond);
            w.visit_block(&node.then_branch);
        });
        if let Some((_, else_branch)) = &node.else_branch {
            self.visit_expr(else_branch);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.with_scope(|w| {
            w.visit_expr(&node.cond);
            w.visit_block(&node.body);
        });
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        self.visit_expr(&node.expr);
        self.bind_pattern(&node.pat);
    }

    fn visit_expr_match(&mut self, node: &'ast syn::ExprMatch) {
        self.visit_expr(&node.expr);
        for arm in &node.arms {
            self.with_scope(|w| {
                w.bind_pattern(&arm.pat);
                if let Some((_, guard)) = &arm.guard {
                    w.visit_expr(guard);
                }
                w.visit_expr(&arm.body);
            });
        }
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn block_kind(expr: &syn::Expr) -> Option<&'static str> {
    match expr {
        syn::Expr::Block(_) => Some("block"),
        syn::Expr::Match(_) => Some("match"),
        syn::Expr::ForLoop(_) => Some("for"),
        syn::Expr::While(_) => Some("while"),
        syn::Expr::Loop(_) => Some("loop"),
        syn::Expr::If(_) => Some("if"),
        _ => None,
    }
}

/// The expression making up the whole of `body`, if it has exactly one statement.
fn sole_expr(body: &syn::Block) -> Option<&syn::Expr> {
    match body.stmts.as_slice() {
        [syn::Stmt::Expr(expr, _)] => Some(expr),
        _ => None,
    }
}

/// First and last source line covered by `stream`'s tokens.
fn line_range(stream: TokenStream) -> Option<(usize, usize)> {
    fn walk(stream: TokenStream, range: &mut Option<(usize, usize)>) {
        for tt in stream {
            let (start, end) = match &tt {
                TokenTree::Group(g) => (g.span_open().start().line, g.span_close().end().line),
                other => (other.span().start().line, other.span().end().line),
            };
            *range = Some(match *range {
                Some((lo, hi)) => (lo.min(start), hi.max(end)),
                None => (start, end),
            });
            if let TokenTree::Group(g) = tt {
                walk(g.stream(), range);
            }
        }
    }
    let mut range = None;
    walk(stream, &mut range);
    range.filter(|&(start, end)| start > 0 && start <= end)
}

/// Tokens strictly between the body braces of a normalized `fn` unit (the
/// signature contains no `{`).
fn fn_body(tokens: &[String]) -> Option<&[String]> {
    let open = tokens.iter().position(|t| t == "{")?;
    match tokens.last() {
        Some(last) if last == "}" && open < tokens.len() - 1 => {
            tokens.get(open + 1..tokens.len() - 1)
        }
        _ => None,
    }
}

/// Rename canonical bindings (`$pN`, `$lN`) to `$bN` by first appearance.
fn renumber(tokens: &[String], renames: &mut BTreeMap<String, String>) -> Vec<String> {
    tokens
        .iter()
        .map(|t| {
            if !is_canonical_binding(t) {
                return t.clone();
            }
            let next = renames.len();
            renames
                .entry(t.clone())
                .or_insert_with(|| format!("$b{next}"))
                .clone()
        })
        .collect()
}

fn is_canonical_binding(token: &str) -> bool {
    token
        .strip_prefix("$p")
        .or_else(|| token.strip_prefix("$l"))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

fn is_binding_name(name: &str) -> bool {
    name.chars()
        .next()
        .is_some_and(|c| c.is_lowercase() || c == '_')
}

/// `const`/`static`/unit-struct items declared directly in `items`, by name.
fn pattern_item_idents<'a>(
    items: impl IntoIterator<Item = &'a syn::Item>,
) -> BTreeMap<String, Ident> {
    items
        .into_iter()
        .filter_map(|item| match item {
            syn::Item::Const(c) => Some(c.ident.clone()),
            syn::Item::Static(s) => Some(s.ident.clone()),
            syn::Item::Struct(s) if matches!(s.fields, syn::Fields::Unit) => Some(s.ident.clone()),
            _ => None,
        })
        .map(|ident| (ident.to_string(), ident))
        .collect()
}

fn block_items(block: &syn::Block) -> impl Iterator<Item = &syn::Item> {
    block.stmts.iter().filter_map(|stmt| match stmt {
        syn::Stmt::Item(item) => Some(item),
        _ => None,
    })
}

fn compact_tokens<T: ToTokens>(node: &T) -> String {
    node.to_token_stream().to_string().replace(' ', "")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::ExactMatchKind;

    fn parse(src: &str) -> syn::File {
        syn::parse_file(src).expect("test source parses")
    }

    const TWO_FNS: &str = r#"
        pub fn process_batch(items: Vec<u64>, scale: u64) -> u64 {
            let header = scale.saturating_mul(3);
            let label = format!("batch {header}");
            println!("{label}");
            let mut acc = 0u64;
            for item in &items {
                let shifted = item.wrapping_mul(31) ^ (item >> 7);
                acc = acc.wrapping_add(shifted).rotate_left(5);
            }
            acc + header
        }

        pub fn digest_records(records: Vec<u64>) -> String {
            let mut out = String::new();
            out.push_str("records:");
            let mut total = 0u64;
            for rec in &records {
                let shifted = rec.wrapping_mul(31) ^ (rec >> 7);
                total = total.wrapping_add(shifted).rotate_left(5);
            }
            out.push_str(&total.to_string());
            out
        }
    "#;

    #[test]
    fn identical_inner_for_blocks_hash_identically_across_unrelated_functions() {
        let units = extract_sub_blocks(&parse(TWO_FNS), 25);
        let fors: Vec<&ExtractedUnit> = units
            .iter()
            .filter(|u| u.symbol_name.contains("#for@"))
            .collect();
        assert_eq!(
            fors.len(),
            2,
            "{:?}",
            units.iter().map(|u| &u.symbol_name).collect::<Vec<_>>()
        );
        assert!(fors.iter().all(|u| u.kind == UnitKind::Block && !u.is_test));
        assert_eq!(fors[0].symbol_name, "process_batch#for@L7-L10");
        assert_eq!(fors[1].symbol_name, "digest_records#for@L18-L21");
        assert!(fors[0].normalized_tokens.len() >= 25);
        assert_eq!(fors[0].strict_blake3, fors[1].strict_blake3);
        assert_eq!(fors[0].literal_blake3, fors[1].literal_blake3);
        assert_eq!(fors[0].blake3_hex, fors[0].literal_blake3);
        assert_eq!(fors[0].strict_tokens, fors[1].strict_tokens);
        // Free variables and block-local bindings are renumbered from `$b0`.
        assert_eq!(
            &fors[0].strict_tokens[..5],
            ["for", "$b0", "in", "&", "$b1"]
        );
        assert!(fors[0].strict_tokens.iter().any(|t| t == "LIT:31"));
        assert!(fors[0].normalized_tokens.iter().any(|t| t == "$INT"));
    }

    #[test]
    fn literal_change_splits_strict_hash_but_not_literal_hash() {
        let src = TWO_FNS.replace("rec >> 7", "rec >> 9");
        let units = extract_sub_blocks(&parse(&src), 25);
        let fors: Vec<&ExtractedUnit> = units
            .iter()
            .filter(|u| u.symbol_name.contains("#for@"))
            .collect();
        assert_eq!(fors.len(), 2);
        assert_ne!(fors[0].strict_blake3, fors[1].strict_blake3);
        assert_eq!(fors[0].literal_blake3, fors[1].literal_blake3);
    }

    #[test]
    fn distinct_free_variables_stay_distinct() {
        // `a + b` vs `a + a`: renumbering must not collapse different bindings.
        let src = r#"
            fn one(a: u64, b: u64) -> u64 { let x = 1; for i in 0..a { let y = a + b * i; println!("{y}"); } x }
            fn two(a: u64, b: u64) -> u64 { let x = 1; for i in 0..a { let y = a + a * i; println!("{y}"); } x }
        "#;
        let units = extract_sub_blocks(&parse(src), 10);
        let fors: Vec<&ExtractedUnit> = units
            .iter()
            .filter(|u| u.symbol_name.contains("#for@"))
            .collect();
        assert_eq!(fors.len(), 2);
        assert_ne!(fors[0].strict_blake3, fors[1].strict_blake3);
    }

    #[test]
    fn whole_body_expression_is_not_extracted_but_nested_blocks_are() {
        let src = r#"
            fn whole(xs: &[i32]) {
                for x in xs {
                    if *x > 10 {
                        println!("big {}", x);
                        println!("really big {}", x);
                    }
                }
            }
        "#;
        let units = extract_sub_blocks(&parse(src), 5);
        let names: Vec<&str> = units.iter().map(|u| u.symbol_name.as_str()).collect();
        assert_eq!(names, ["whole#if@L4-L7"]);
    }

    #[test]
    fn small_blocks_are_skipped_and_names_are_qualified_with_test_context() {
        let src = r#"
            fn tiny(x: bool) -> u8 { let y = 0; if x { 1 } else { y } }

            #[cfg(test)]
            mod tests {
                struct Probe;
                impl Probe {
                    fn check(&self, v: Option<u32>) -> u32 {
                        let fallback = 7;
                        match v {
                            Some(n) => n.saturating_mul(2).saturating_add(fallback),
                            None => fallback.saturating_sub(1),
                        }
                    }
                }
                trait Doubler {
                    fn double(&self, v: u32) -> u32 {
                        let mut acc = v;
                        loop {
                            acc = acc.wrapping_mul(2);
                            if acc > 100 { break acc; }
                        }
                    }
                }
            }
        "#;
        let units = extract_sub_blocks(&parse(src), 15);
        let names: Vec<&str> = units.iter().map(|u| u.symbol_name.as_str()).collect();
        assert_eq!(
            names,
            [
                "tests::Probe::check#match@L10-L13",
                "tests::Doubler::double#loop@L19-L22"
            ]
        );
        assert!(units.iter().all(|u| u.is_test));
    }

    #[test]
    fn let_ref_shadowing_outer_lowercase_const_normalizes_as_local() {
        let src = r#"
            const foo: u32 = 7;
            fn with_shadow(xs: &[u32]) -> u32 {
                let ref foo = xs[0];
                let mut total = 0u32;
                for x in xs {
                    let v = x.wrapping_add(*foo).wrapping_mul(3);
                    total = total.wrapping_add(v ^ 5);
                }
                total
            }
            fn without_const(ys: &[u32]) -> u32 {
                let ref bar = ys[0];
                let mut acc = 0u32;
                for y in ys {
                    let v = y.wrapping_add(*bar).wrapping_mul(3);
                    acc = acc.wrapping_add(v ^ 5);
                }
                acc
            }
        "#;
        let units = extract_sub_blocks(&parse(src), 10);
        assert_eq!(units.len(), 2, "{units:#?}");
        assert_eq!(units[0].strict_blake3, units[1].strict_blake3);
    }

    #[test]
    fn recursion_into_enclosing_fn_normalizes_to_self_fn() {
        let src = r#"
            fn walk_a(n: u32) -> u32 { let base = 1; if n > 0 { let m = n - 1; return walk_a(m) + base; } base }
            fn walk_b(k: u32) -> u32 { let one = 1; if k > 0 { let m = k - 1; return walk_b(m) + one; } one }
        "#;
        let units = extract_sub_blocks(&parse(src), 10);
        assert_eq!(units.len(), 2);
        assert!(units[0].strict_tokens.iter().any(|t| t == "$SELF_FN"));
        assert_eq!(units[0].strict_blake3, units[1].strict_blake3);
    }

    fn unit(
        repo: &str,
        path: &str,
        kind: UnitKind,
        symbol: &str,
        lines: (usize, usize),
    ) -> CodeUnitRef {
        CodeUnitRef {
            repo: repo.to_owned(),
            path: path.to_owned(),
            kind,
            symbol: symbol.to_owned(),
            start_line: lines.0,
            end_line: lines.1,
            line_count: lines.1 - lines.0 + 1,
            token_count: 0,
            blake3: String::new(),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
        }
    }

    fn clone_match(left: CodeUnitRef, right: CodeUnitRef) -> CloneMatch {
        CloneMatch {
            kind: left.kind,
            jaccard: 1.0,
            containment: 1.0,
            shared_shingles: 10,
            exact_ast_match: ExactMatchKind::ExactNormalizedAst,
            left,
            right,
        }
    }

    #[test]
    fn filter_drops_blocks_inside_matched_functions_and_keeps_genuine_sub_clones() {
        let matches = vec![
            // Whole functions already matched: their inner blocks are noise.
            clone_match(
                unit("a", "x.rs", UnitKind::Function, "f", (1, 30)),
                unit("b", "y.rs", UnitKind::Function, "g", (10, 40)),
            ),
            clone_match(
                unit("a", "x.rs", UnitKind::Block, "f#for@L5-L9", (5, 9)),
                unit("b", "y.rs", UnitKind::Block, "g#for@L14-L18", (14, 18)),
            ),
            // Reversed orientation is still enclosed.
            clone_match(
                unit("b", "y.rs", UnitKind::Block, "g#if@L20-L25", (20, 25)),
                unit("a", "x.rs", UnitKind::Block, "f#if@L11-L16", (11, 16)),
            ),
            // Nested in the matched `if` blocks above.
            clone_match(
                unit("a", "x.rs", UnitKind::Block, "f#match@L12-L15", (12, 15)),
                unit("b", "y.rs", UnitKind::Block, "g#match@L21-L24", (21, 24)),
            ),
            // Same files, but the right side lies outside the matched function `g`.
            clone_match(
                unit("a", "x.rs", UnitKind::Block, "f#loop@L20-L28", (20, 28)),
                unit("b", "y.rs", UnitKind::Block, "h#loop@L50-L58", (50, 58)),
            ),
            // Different file pair entirely: genuine sub-function clone.
            clone_match(
                unit("a", "z.rs", UnitKind::Block, "p#for@L3-L8", (3, 8)),
                unit("c", "w.rs", UnitKind::Block, "q#for@L30-L35", (30, 35)),
            ),
        ];
        let kept: Vec<String> = filter_redundant_block_matches(matches)
            .into_iter()
            .map(|m| format!("{}~{}", m.left.symbol, m.right.symbol))
            .collect();
        assert_eq!(
            kept,
            [
                "f~g",
                "f#loop@L20-L28~h#loop@L50-L58",
                "p#for@L3-L8~q#for@L30-L35"
            ]
        );
    }

    #[test]
    fn filter_never_lets_equal_blocks_suppress_each_other() {
        let a = clone_match(
            unit("a", "x.rs", UnitKind::Block, "f#for@L5-L9", (5, 9)),
            unit("b", "y.rs", UnitKind::Block, "g#for@L14-L18", (14, 18)),
        );
        let b = clone_match(
            unit("a", "x.rs", UnitKind::Block, "f#block@L5-L9", (5, 9)),
            unit("b", "y.rs", UnitKind::Block, "g#block@L14-L18", (14, 18)),
        );
        assert_eq!(filter_redundant_block_matches(vec![a, b]).len(), 2);
    }
}
