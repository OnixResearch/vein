//! Syntactic anti-unification of same-file function pairs.
//!
//! Two functions that are strictly alpha-equivalent except for literal tokens are merged
//! into one private helper whose differing literals become parameters. A literal becomes
//! a parameter (a *hole*) only when the replacement is provably type- and
//! behavior-preserving:
//!
//! - it sits in a plain runtime expression position (never in a pattern, type, array
//!   length, generic argument, `const` block, nested item, attribute, macro input, or
//!   non-`move` `async` block/closure);
//! - both sides have the same literal kind and an exactly known `Copy + 'static` type
//!   (`&'static str`, `&'static [u8; N]`, `u8`, `char`, `bool`, matching explicit numeric
//!   suffixes, or — via [`anti_unify_with_inferred`] — matching caller-inferred primitive
//!   types for unsuffixed numeric literals whose values fit);
//! - if it sits inside a closure body, capturing a `Copy + 'static` parameter cannot break
//!   coercion to a bare `fn(...)` pointer (`E0308`) or escape as a non-`move` borrow of the
//!   helper's stack frame (`E0373`);
//! - it is not borrowed (which could rely on `'static` rvalue promotion);
//! - adding a reference-typed hole does not invalidate elided lifetimes in the return type.
//!
//! [`anti_unify_with_closures`] additionally lifts differing eagerly evaluated primitive
//! operators, binary `Self` methods, and predicate methods into generic `F: Fn(..) -> ..`
//! closure parameters of the helper.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{LineColumn, Literal, TokenStream, TokenTree};
use quote::ToTokens;
use syn::ext::IdentExt;
use syn::visit::Visit;

use super::edits::{
    block_byte_span, first_sig_token_span, fn_item_start_byte, line_col_to_byte_offset,
    line_indent_at_offset,
};
use super::equivalence::{EquivalenceCheck, attr_name, check_strict_alpha_equivalence};
use super::planner::build_delegation_call;
use super::resolve::{FileImportEnv, file_idents};
use crate::normalize::is_int_type;

/// Attributes carried from the canonical function onto the synthesized helper: `cfg` keeps
/// the helper compiled exactly when its callers are; lint and inlining hints are harmless.
const HELPER_ATTRS: &[&str] = &["cfg", "allow", "expect", "inline", "cold"];

/// One synthesized parameter of the shared helper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Hole {
    /// Parameter name (collision-free in both functions).
    pub name: String,
    /// Exact Rust type of both literals.
    pub ty: String,
    /// Literal token text in the canonical (left) function.
    pub left: String,
    /// Literal token text in the duplicate (right) function.
    pub right: String,
}

/// Holes of a literal-only divergent pair plus their byte spans in the canonical source.
#[derive(Debug)]
pub(super) struct AntiUnification {
    pub holes: Vec<Hole>,
    /// `(start_byte, end_byte, hole_index)` of every differing literal in the canonical
    /// function's source.
    left_sites: Vec<(usize, usize, usize)>,
}

impl AntiUnification {
    /// Canonical-side literal arguments, in parameter order.
    pub(super) fn left_args(&self) -> Vec<String> {
        self.holes.iter().map(|h| h.left.clone()).collect()
    }

    /// Duplicate-side literal arguments, in parameter order.
    pub(super) fn right_args(&self) -> Vec<String> {
        self.holes.iter().map(|h| h.right.clone()).collect()
    }

    /// Byte-span edits replacing each canonical differing literal with its parameter name.
    pub(super) fn site_edits(&self) -> Result<Vec<(usize, usize, String)>, String> {
        self.left_sites
            .iter()
            .map(|&(start, end, idx)| {
                let hole = self
                    .holes
                    .get(idx)
                    .ok_or_else(|| "hole index out of range".to_owned())?;
                Ok((start, end, hole.name.clone()))
            })
            .collect()
    }
}

type SpanKey = (usize, usize);

fn key(lc: LineColumn) -> SpanKey {
    (lc.line, lc.column)
}

/// Per-site context flags for a candidate `ExprLit` in plain expression position.
#[derive(Debug, Clone, Copy, Default)]
struct SiteFlags {
    /// Literal is (transitively) borrowed by `&`/`&mut` or a `ref` pattern.
    borrowed: bool,
    /// Literal occurs inside a closure body (`move` or non-`move`).
    in_closure: bool,
    /// Literal occurs inside at least one non-`move` closure body.
    in_non_move_closure: bool,
    /// Literal occurs inside a bare `fn(...)` pointer coercion context (`let _: fn(...) = ...`
    /// or `... as fn(...)`).
    in_bare_fn_context: bool,
}

/// Whether `ty` contains any bare function pointer type `fn(...) -> ...`.
fn type_contains_bare_fn(ty: &syn::Type) -> bool {
    #[derive(Default)]
    struct BareFnScan {
        found: bool,
    }
    impl<'ast> Visit<'ast> for BareFnScan {
        fn visit_type_bare_fn(&mut self, node: &'ast syn::TypeBareFn) {
            self.found = true;
            syn::visit::visit_type_bare_fn(self, node);
        }
    }
    let mut scan = BareFnScan::default();
    scan.visit_type(ty);
    scan.found
}

/// Whether `ty` contains `impl Trait` or `dyn Trait`, which could return a closure that
/// would fail borrow-checking (`E0373`) if a non-`move` closure began borrowing a helper
/// parameter.
fn type_may_capture_closure(ty: &syn::Type) -> bool {
    #[derive(Default)]
    struct ClosureRetScan {
        found: bool,
    }
    impl<'ast> Visit<'ast> for ClosureRetScan {
        fn visit_type_impl_trait(&mut self, node: &'ast syn::TypeImplTrait) {
            self.found = true;
            syn::visit::visit_type_impl_trait(self, node);
        }

        fn visit_type_trait_object(&mut self, node: &'ast syn::TypeTraitObject) {
            self.found = true;
            syn::visit::visit_type_trait_object(self, node);
        }
    }
    let mut scan = ClosureRetScan::default();
    scan.visit_type(ty);
    scan.found
}

/// Restrictions derived from the enclosing function signature(s) for closure captures.
#[derive(Debug, Clone, Copy, Default)]
struct ClosureReturnContext {
    ret_has_bare_fn: bool,
    ret_may_capture_closure: bool,
}

impl ClosureReturnContext {
    fn of_sigs(left: &syn::Signature, right: &syn::Signature) -> Self {
        let check = |sig: &syn::Signature, pred: fn(&syn::Type) -> bool| match &sig.output {
            syn::ReturnType::Type(_, ty) => pred(ty),
            syn::ReturnType::Default => false,
        };
        Self {
            ret_has_bare_fn: check(left, type_contains_bare_fn)
                || check(right, type_contains_bare_fn),
            ret_may_capture_closure: check(left, type_may_capture_closure)
                || check(right, type_may_capture_closure),
        }
    }
}

/// Positions of `ExprLit`s that may be replaced by a runtime parameter, mapped to their
/// borrow and closure-capture context flags.
#[derive(Default)]
struct HoleSites {
    forbidden: usize,
    borrowed: usize,
    in_closure: usize,
    in_non_move_closure: usize,
    in_bare_fn_context: usize,
    sites: BTreeMap<SpanKey, SiteFlags>,
}

impl HoleSites {
    fn of_block(block: &syn::Block) -> BTreeMap<SpanKey, SiteFlags> {
        let mut scan = Self::default();
        scan.visit_block(block);
        scan.sites
    }

    fn of_expr(expr: &syn::Expr) -> BTreeMap<SpanKey, SiteFlags> {
        let mut scan = Self::default();
        scan.visit_expr(expr);
        scan.sites
    }

    fn forbid(&mut self, f: impl FnOnce(&mut Self)) {
        self.forbidden += 1;
        f(self);
        self.forbidden -= 1;
    }

    fn borrow(&mut self, f: impl FnOnce(&mut Self)) {
        self.borrowed += 1;
        f(self);
        self.borrowed -= 1;
    }
}

/// Whether `pat` contains any `ref` / `ref mut` binding that borrows the matched value
/// (and therefore can trigger `'static` rvalue promotion on literals in the initializer or
/// scrutinee).
fn pat_has_by_ref(pat: &syn::Pat) -> bool {
    #[derive(Default)]
    struct ByRefScan {
        found: bool,
    }

    impl<'ast> Visit<'ast> for ByRefScan {
        fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
            if node.by_ref.is_some() {
                self.found = true;
            }
            syn::visit::visit_pat_ident(self, node);
        }
    }

    let mut scan = ByRefScan::default();
    scan.visit_pat(pat);
    scan.found
}

impl<'ast> Visit<'ast> for HoleSites {
    fn visit_expr_lit(&mut self, node: &'ast syn::ExprLit) {
        if self.forbidden == 0 {
            self.sites.insert(
                key(node.lit.span().start()),
                SiteFlags {
                    borrowed: self.borrowed > 0,
                    in_closure: self.in_closure > 0,
                    in_non_move_closure: self.in_non_move_closure > 0,
                    in_bare_fn_context: self.in_bare_fn_context > 0,
                },
            );
        }
    }

    fn visit_pat(&mut self, node: &'ast syn::Pat) {
        self.forbid(|s| syn::visit::visit_pat(s, node));
    }

    fn visit_type(&mut self, node: &'ast syn::Type) {
        self.forbid(|s| syn::visit::visit_type(s, node));
    }

    fn visit_item(&mut self, node: &'ast syn::Item) {
        self.forbid(|s| syn::visit::visit_item(s, node));
    }

    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        self.forbid(|s| syn::visit::visit_attribute(s, node));
    }

    fn visit_generic_argument(&mut self, node: &'ast syn::GenericArgument) {
        self.forbid(|s| syn::visit::visit_generic_argument(s, node));
    }

    fn visit_expr_const(&mut self, node: &'ast syn::ExprConst) {
        self.forbid(|s| syn::visit::visit_expr_const(s, node));
    }

    fn visit_expr_repeat(&mut self, node: &'ast syn::ExprRepeat) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_expr(&node.expr);
        self.forbid(|s| s.visit_expr(&node.len));
    }

    fn visit_expr_reference(&mut self, node: &'ast syn::ExprReference) {
        self.borrow(|s| syn::visit::visit_expr_reference(s, node));
    }

    fn visit_expr_cast(&mut self, node: &'ast syn::ExprCast) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        let bare_fn = type_contains_bare_fn(&node.ty);
        if bare_fn {
            self.in_bare_fn_context += 1;
            self.visit_expr(&node.expr);
            self.in_bare_fn_context -= 1;
        } else {
            self.visit_expr(&node.expr);
        }
        self.visit_type(&node.ty);
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_pat(&node.pat);
        let bare_fn = matches!(&node.pat, syn::Pat::Type(pt) if type_contains_bare_fn(&pt.ty));
        if let Some(init) = &node.init {
            if bare_fn {
                self.in_bare_fn_context += 1;
            }
            if pat_has_by_ref(&node.pat) {
                self.borrow(|s| s.visit_expr(&init.expr));
            } else {
                self.visit_expr(&init.expr);
            }
            if bare_fn {
                self.in_bare_fn_context -= 1;
            }
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_pat(&node.pat);
        if pat_has_by_ref(&node.pat) {
            self.borrow(|s| s.visit_expr(&node.expr));
        } else {
            self.visit_expr(&node.expr);
        }
    }

    fn visit_expr_match(&mut self, node: &'ast syn::ExprMatch) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        if node.arms.iter().any(|arm| pat_has_by_ref(&arm.pat)) {
            self.borrow(|s| s.visit_expr(&node.expr));
        } else {
            self.visit_expr(&node.expr);
        }
        for arm in &node.arms {
            self.visit_arm(arm);
        }
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        // Non-`move` `async` closures return a Future borrowing their captures,
        // mirroring non-`move` `async` blocks: forbid them conservatively.
        if node.asyncness.is_some() && node.capture.is_none() {
            self.forbid(|s| syn::visit::visit_expr_closure(s, node));
            return;
        }
        let non_move = node.capture.is_none();
        self.in_closure += 1;
        if non_move {
            self.in_non_move_closure += 1;
        }
        syn::visit::visit_expr_closure(self, node);
        if non_move {
            self.in_non_move_closure -= 1;
        }
        self.in_closure -= 1;
    }

    fn visit_expr_async(&mut self, node: &'ast syn::ExprAsync) {
        if node.capture.is_some() {
            syn::visit::visit_expr_async(self, node);
        } else {
            self.forbid(|s| syn::visit::visit_expr_async(s, node));
        }
    }
}

fn literal_tokens(stream: TokenStream, out: &mut Vec<Literal>) {
    for tree in stream {
        match tree {
            TokenTree::Group(g) => literal_tokens(g.stream(), out),
            TokenTree::Literal(lit) => out.push(lit),
            TokenTree::Ident(_) | TokenTree::Punct(_) => {}
        }
    }
}

/// Every identifier (unraw) appearing in `stream`, including macro inputs.
pub(super) fn idents_in(stream: TokenStream, out: &mut BTreeSet<String>) {
    for tree in stream {
        match tree {
            TokenTree::Group(g) => idents_in(g.stream(), out),
            TokenTree::Ident(id) => {
                out.insert(id.unraw().to_string());
            }
            TokenTree::Literal(_) | TokenTree::Punct(_) => {}
        }
    }
}

fn int_fits(lit: &syn::LitInt, suffix: &str) -> Result<(), String> {
    let fits = match suffix {
        "u8" => lit.base10_parse::<u8>().is_ok(),
        "u16" => lit.base10_parse::<u16>().is_ok(),
        "u32" => lit.base10_parse::<u32>().is_ok(),
        "u64" | "usize" => lit.base10_parse::<u64>().is_ok(),
        "u128" => lit.base10_parse::<u128>().is_ok(),
        "i8" => lit.base10_parse::<i8>().is_ok(),
        "i16" => lit.base10_parse::<i16>().is_ok(),
        "i32" => lit.base10_parse::<i32>().is_ok(),
        "i64" | "isize" => lit.base10_parse::<i64>().is_ok(),
        "i128" => lit.base10_parse::<i128>().is_ok(),
        _ => return Err(format!("unsupported integer suffix `{suffix}`")),
    };
    if fits {
        Ok(())
    } else {
        Err(format!(
            "integer literal `{lit}` does not fit `{suffix}` as a standalone argument"
        ))
    }
}

/// `(start_line, start_column, end_line, end_column)` of one literal token, as reported by
/// `proc_macro2` span locations in its own function's source. Keys the optional inferred
/// primitive types handed to [`anti_unify_with_inferred`].
pub(super) type LiteralSpanKey = (usize, usize, usize, usize);

fn literal_span_key(lit: &Literal) -> LiteralSpanKey {
    let (start, end) = (lit.span().start(), lit.span().end());
    (start.line, start.column, end.line, end.column)
}

/// Effective numeric type of a literal: its explicit suffix, else the inferred type.
/// A suffix contradicting the inferred type is an error.
fn effective_numeric_type<'a>(
    lit: &Literal,
    suffix: &'a str,
    inferred: Option<&'a str>,
) -> Result<Option<&'a str>, String> {
    if suffix.is_empty() {
        return Ok(inferred);
    }
    match inferred {
        Some(ty) if ty != suffix => Err(format!(
            "literal `{lit}` has suffix `{suffix}` but an inferred type of `{ty}`"
        )),
        _ => Ok(Some(suffix)),
    }
}

fn float_fits(lit: &syn::LitFloat, ty: &str) -> Result<(), String> {
    let finite = match ty {
        "f32" => lit.base10_parse::<f32>().is_ok_and(f32::is_finite),
        "f64" => lit.base10_parse::<f64>().is_ok_and(f64::is_finite),
        _ => return Err(format!("unsupported float type `{ty}`")),
    };
    if finite {
        Ok(())
    } else {
        Err(format!("float literal `{lit}` does not fit `{ty}`"))
    }
}

/// Exact Rust type shared by two differing literals, or why none can be proven.
///
/// Unsuffixed numeric literals take their type from context; they become holes only when
/// `inferred_left` / `inferred_right` supply the same primitive type and both literal
/// values fit it.
fn hole_type(
    left: &Literal,
    right: &Literal,
    inferred_left: Option<&str>,
    inferred_right: Option<&str>,
) -> Result<String, String> {
    use syn::Lit;
    let mismatch = || {
        format!("literals `{left}` vs `{right}` have different kinds or no provable shared type")
    };
    match (Lit::new(left.clone()), Lit::new(right.clone())) {
        (Lit::Str(a), Lit::Str(b)) if a.suffix().is_empty() && b.suffix().is_empty() => {
            Ok("&'static str".to_owned())
        }
        (Lit::ByteStr(a), Lit::ByteStr(b))
            if a.suffix().is_empty()
                && b.suffix().is_empty()
                && a.value().len() == b.value().len() =>
        {
            Ok(format!("&'static [u8; {}]", a.value().len()))
        }
        (Lit::Byte(a), Lit::Byte(b)) if a.suffix().is_empty() && b.suffix().is_empty() => {
            Ok("u8".to_owned())
        }
        (Lit::Char(a), Lit::Char(b)) if a.suffix().is_empty() && b.suffix().is_empty() => {
            Ok("char".to_owned())
        }
        (Lit::Bool(_), Lit::Bool(_)) => Ok("bool".to_owned()),
        (Lit::Int(a), Lit::Int(b)) => {
            let ta = effective_numeric_type(left, a.suffix(), inferred_left)?;
            let tb = effective_numeric_type(right, b.suffix(), inferred_right)?;
            match (ta, tb) {
                (Some(ta), Some(tb)) if ta == tb => {
                    int_fits(&a, ta)?;
                    int_fits(&b, ta)?;
                    Ok(ta.to_owned())
                }
                (Some(ta), Some(tb)) => Err(format!(
                    "integer literals `{left}` vs `{right}` have different types `{ta}` vs `{tb}`"
                )),
                _ => Err(format!(
                    "integer literals `{left}` vs `{right}` need the same explicit type suffix or inferred type (unsuffixed integers take their type from context)"
                )),
            }
        }
        (Lit::Float(a), Lit::Float(b)) => {
            let ta = effective_numeric_type(left, a.suffix(), inferred_left)?;
            let tb = effective_numeric_type(right, b.suffix(), inferred_right)?;
            match (ta, tb) {
                (Some(ta), Some(tb)) if ta == tb && matches!(ta, "f32" | "f64") => {
                    float_fits(&a, ta)?;
                    float_fits(&b, ta)?;
                    Ok(ta.to_owned())
                }
                _ => Err(format!(
                    "float literals `{left}` vs `{right}` need the same explicit or inferred `f32`/`f64` type (unsuffixed floats take their type from context)"
                )),
            }
        }
        _ => Err(mismatch()),
    }
}

fn is_reference_type(ty: &str) -> bool {
    ty.starts_with('&')
}

/// Primitive scalar/slice type names that carry no lifetime parameters.
pub(super) const PRIMITIVE_TYPES: &[&str] = &[
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
    "i128", "isize", "f16", "f32", "f64", "f128",
];

/// Owned standard-library leaf types with zero generic/lifetime parameters.
const STD_OWNED_LEAF_TYPES: &[&str] = &["String", "PathBuf", "OsString", "CString"];

/// Whether `path` names a bare stdlib item (`Option`) or one rooted in `std`/`core`/`alloc`
/// (`std::option::Option`) with no generic arguments on any prefix segment.
fn is_std_or_bare_path(path: &syn::Path) -> bool {
    let len = path.segments.len();
    if len == 0 {
        return false;
    }
    if len == 1 {
        return path.leading_colon.is_none();
    }
    let root_ok = path
        .segments
        .first()
        .is_some_and(|seg| matches!(seg.ident.to_string().as_str(), "std" | "core" | "alloc"));
    let prefixes_plain = path
        .segments
        .iter()
        .take(len - 1)
        .all(|seg| matches!(seg.arguments, syn::PathArguments::None));
    root_ok && prefixes_plain
}

/// Valid type-argument count range `(min, max)` for known lifetime-free stdlib containers.
fn std_container_arity(name: &str) -> Option<(usize, usize)> {
    match name {
        "Option" | "PhantomData" => Some((1, 1)),
        "Vec" | "Box" | "BTreeSet" | "HashSet" | "Arc" | "Rc" => Some((1, 2)),
        "Result" => Some((2, 2)),
        "BTreeMap" | "HashMap" => Some((2, 3)),
        _ => None,
    }
}

/// Whether `ty` is provably safe for a function gaining a `&'static ...` parameter.
///
/// When `allow_explicit_lifetimes` is `false` (used for input parameters), every reference
/// and every lifetime-parameterized type is rejected so only provably lifetime-free inputs
/// pass. When `allow_explicit_lifetimes` is `true` (used for the return type), explicit
/// non-`_` lifetimes (`&'a T`, `&'static T`, `Slice<'a>`, `std::str::Chars<'a>`) are also
/// accepted while bare nominal types (`Slice`, `std::str::Chars`), bare `&T`, `'_`, and
/// `impl Trait` are rejected.
fn type_elision_safe(
    ty: &syn::Type,
    type_params: &BTreeSet<String>,
    allow_explicit_lifetimes: bool,
) -> bool {
    match ty {
        syn::Type::Never(_) => true,
        syn::Type::Tuple(t) => t
            .elems
            .iter()
            .all(|e| type_elision_safe(e, type_params, allow_explicit_lifetimes)),
        syn::Type::Array(a) => type_elision_safe(&a.elem, type_params, allow_explicit_lifetimes),
        syn::Type::Slice(s) => type_elision_safe(&s.elem, type_params, allow_explicit_lifetimes),
        syn::Type::Paren(p) => type_elision_safe(&p.elem, type_params, allow_explicit_lifetimes),
        syn::Type::Group(g) => type_elision_safe(&g.elem, type_params, allow_explicit_lifetimes),
        syn::Type::Ptr(p) => type_elision_safe(&p.elem, type_params, allow_explicit_lifetimes),
        syn::Type::Reference(r) => {
            allow_explicit_lifetimes
                && r.lifetime.as_ref().is_some_and(|lt| lt.ident != "_")
                && type_elision_safe(&r.elem, type_params, allow_explicit_lifetimes)
        }
        syn::Type::Path(p) => {
            if p.qself.is_some() {
                return false;
            }
            let Some(last) = p.path.segments.last() else {
                return false;
            };
            let name = last.ident.unraw().to_string();
            let single_bare = p.path.leading_colon.is_none() && p.path.segments.len() == 1;

            match &last.arguments {
                syn::PathArguments::None => {
                    if single_bare
                        && (PRIMITIVE_TYPES.contains(&name.as_str()) || type_params.contains(&name))
                    {
                        return true;
                    }
                    is_std_or_bare_path(&p.path) && STD_OWNED_LEAF_TYPES.contains(&name.as_str())
                }
                syn::PathArguments::AngleBracketed(ab) => {
                    // Reject generic arguments on prefix segments (e.g. `Outer<...>::Inner`).
                    if !p
                        .path
                        .segments
                        .iter()
                        .take(p.path.segments.len().saturating_sub(1))
                        .all(|seg| matches!(seg.arguments, syn::PathArguments::None))
                    {
                        return false;
                    }
                    // Known lifetime-free stdlib containers: no lifetime args, valid type arity,
                    // and every type argument recursively safe.
                    if is_std_or_bare_path(&p.path)
                        && let Some((min, max)) = std_container_arity(&name)
                    {
                        let mut type_args = 0usize;
                        let all_ok = ab.args.iter().all(|arg| match arg {
                            syn::GenericArgument::Type(t) => {
                                type_args += 1;
                                type_elision_safe(t, type_params, allow_explicit_lifetimes)
                            }
                            syn::GenericArgument::Const(_) => true,
                            _ => false,
                        });
                        return all_ok && (min..=max).contains(&type_args);
                    }
                    // For arbitrary nominal types in return position, require at least one
                    // explicit non-`_` lifetime argument and recursively validate all args.
                    if !allow_explicit_lifetimes {
                        return false;
                    }
                    let mut has_explicit_lt = false;
                    let all_ok = ab.args.iter().all(|arg| match arg {
                        syn::GenericArgument::Lifetime(lt) => {
                            if lt.ident == "_" {
                                false
                            } else {
                                has_explicit_lt = true;
                                true
                            }
                        }
                        syn::GenericArgument::Type(t) => type_elision_safe(t, type_params, true),
                        syn::GenericArgument::Const(_) => true,
                        _ => false,
                    });
                    all_ok && has_explicit_lt
                }
                syn::PathArguments::Parenthesized(_) => false,
            }
        }
        _ => false,
    }
}

/// Whether appending a `&'static ...` parameter to `sig` is provably safe against breaking
/// Rust's output lifetime elision (`E0106`).
fn sig_safe_for_ref_hole(sig: &syn::Signature) -> bool {
    let syn::ReturnType::Type(_, output_ty) = &sig.output else {
        return true;
    };
    let type_params: BTreeSet<String> = sig
        .generics
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Type(t) => Some(t.ident.unraw().to_string()),
            _ => None,
        })
        .collect();
    let inputs_lifetime_free = sig.inputs.iter().all(|arg| match arg {
        syn::FnArg::Typed(pat_ty) => type_elision_safe(&pat_ty.ty, &type_params, false),
        syn::FnArg::Receiver(_) => false,
    });
    inputs_lifetime_free || type_elision_safe(output_ty, &type_params, true)
}

fn self_references(func: &syn::ItemFn) -> bool {
    let mut idents = BTreeSet::new();
    idents_in(func.block.to_token_stream(), &mut idents);
    idents.contains(&func.sig.ident.unraw().to_string())
}

/// Whether `expr` retains meaningful AST structure (operations, calls, control flow,
/// constructors, field/index projections, closures, casts, macros) rather than reducing
/// to a bare literal/identifier pass-through (e.g., `fn a_shared(param_0: T) -> T { param_0 }`).
fn expr_retains_structure(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(_) | syn::Expr::Path(_) => false,
        syn::Expr::Paren(p) => expr_retains_structure(&p.expr),
        syn::Expr::Group(g) => expr_retains_structure(&g.expr),
        syn::Expr::Return(r) => r.expr.as_deref().is_some_and(expr_retains_structure),
        syn::Expr::Block(b) => body_retains_structure(&b.block.stmts),
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_) | syn::UnOp::Not(_)) => {
            expr_retains_structure(&u.expr)
        }
        syn::Expr::Tuple(t) => t.elems.iter().any(expr_retains_structure),
        _ => true,
    }
}

/// Whether a block's statements retain real operations or control flow once differing
/// literals are replaced by parameters.
fn body_retains_structure(stmts: &[syn::Stmt]) -> bool {
    for stmt in stmts {
        match stmt {
            syn::Stmt::Expr(expr, _) => {
                if expr_retains_structure(expr) {
                    return true;
                }
            }
            syn::Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    if expr_retains_structure(&init.expr) {
                        return true;
                    }
                    if let Some((_, diverge)) = &init.diverge
                        && expr_retains_structure(diverge)
                    {
                        return true;
                    }
                }
            }
            syn::Stmt::Item(_) | syn::Stmt::Macro(_) => return true,
        }
    }
    false
}

/// Anti-unify the bodies of `left` (canonical, sliced from `left_src`) and `right`, which
/// must already be strictly alpha-equivalent modulo literal tokens.
pub(super) fn anti_unify(
    left_src: &str,
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    max_params: usize,
) -> Result<AntiUnification, String> {
    anti_unify_with_inferred(
        left_src,
        left,
        right,
        max_params,
        &BTreeMap::new(),
        &BTreeMap::new(),
    )
}

/// Input bundle for [`collect_literal_holes`].
struct LiteralHoleInput<'a> {
    left_src: &'a str,
    left_stream: TokenStream,
    right_stream: TokenStream,
    left_sites: &'a BTreeMap<SpanKey, SiteFlags>,
    right_sites: &'a BTreeMap<SpanKey, SiteFlags>,
    max_params: usize,
    inferred_left: &'a BTreeMap<LiteralSpanKey, String>,
    inferred_right: &'a BTreeMap<LiteralSpanKey, String>,
    closure_ctx: ClosureReturnContext,
    taken: &'a BTreeSet<String>,
}

/// Shared literal hole discovery over two aligned token streams and their [`HoleSites`].
fn collect_literal_holes(input: LiteralHoleInput<'_>) -> Result<AntiUnification, String> {
    let LiteralHoleInput {
        left_src,
        left_stream,
        right_stream,
        left_sites,
        right_sites,
        max_params,
        inferred_left,
        inferred_right,
        closure_ctx,
        taken,
    } = input;
    let (mut left_lits, mut right_lits) = (Vec::new(), Vec::new());
    literal_tokens(left_stream, &mut left_lits);
    literal_tokens(right_stream, &mut right_lits);
    if left_lits.len() != right_lits.len() {
        return Err("literal token sequences are misaligned".to_owned());
    }

    let mut holes: Vec<Hole> = Vec::new();
    let mut by_pair: BTreeMap<(String, String, String), usize> = BTreeMap::new();
    let mut sites = Vec::new();
    for (l, r) in left_lits.iter().zip(&right_lits) {
        let (lt, rt) = (l.to_string(), r.to_string());
        if lt == rt {
            continue;
        }
        let position_err = || {
            format!(
                "differing literal `{lt}` vs `{rt}` is not in a plain expression position (pattern, macro input, type, array length, const context, nested item, or non-`move` async block/closure)"
            )
        };
        let l_flags = *left_sites
            .get(&key(l.span().start()))
            .ok_or_else(position_err)?;
        let r_flags = *right_sites
            .get(&key(r.span().start()))
            .ok_or_else(position_err)?;
        let ty = hole_type(
            l,
            r,
            inferred_left.get(&literal_span_key(l)).map(String::as_str),
            inferred_right.get(&literal_span_key(r)).map(String::as_str),
        )?;
        if l_flags.borrowed || r_flags.borrowed {
            return Err(format!(
                "borrowed literal `{lt}` vs `{rt}` may rely on `'static` promotion"
            ));
        }
        if (l_flags.in_closure || r_flags.in_closure)
            && (l_flags.in_bare_fn_context
                || r_flags.in_bare_fn_context
                || closure_ctx.ret_has_bare_fn)
        {
            return Err(format!(
                "differing literal `{lt}` vs `{rt}` inside a closure may coerce to a bare `fn(...)` pointer"
            ));
        }
        if (l_flags.in_non_move_closure || r_flags.in_non_move_closure)
            && closure_ctx.ret_may_capture_closure
        {
            return Err(format!(
                "differing literal `{lt}` vs `{rt}` inside a non-`move` closure may outlive the helper function"
            ));
        }
        let pair = (lt.clone(), rt.clone(), ty.clone());
        let idx = match by_pair.get(&pair) {
            Some(&idx) => idx,
            None => {
                let idx = holes.len();
                by_pair.insert(pair, idx);
                holes.push(Hole {
                    name: String::new(),
                    ty,
                    left: lt,
                    right: rt,
                });
                idx
            }
        };
        let start = line_col_to_byte_offset(left_src, l.span().start());
        let end = line_col_to_byte_offset(left_src, l.span().end());
        let (Some(start), Some(end)) = (start, end) else {
            return Err("unable to map literal byte span".to_owned());
        };
        sites.push((start, end, idx));
    }

    if holes.is_empty() {
        return Err("no differing literals to parameterize".to_owned());
    }
    if holes.len() > max_params {
        return Err(format!(
            "{} distinct literal differences exceed the limit of {max_params} parameters",
            holes.len()
        ));
    }

    let mut prefix = "param".to_owned();
    while (0..holes.len()).any(|i| taken.contains(&format!("{prefix}_{i}"))) {
        prefix.push('_');
    }
    for (i, hole) in holes.iter_mut().enumerate() {
        hole.name = format!("{prefix}_{i}");
    }

    Ok(AntiUnification {
        holes,
        left_sites: sites,
    })
}

/// [`anti_unify`] with optional inferred primitive types for literal tokens, keyed by
/// [`LiteralSpanKey`] in each function's own source.
///
/// An unsuffixed numeric literal pair becomes a hole only when both sides carry the same
/// inferred primitive type (or a suffix equal to the other side's inferred type) and both
/// values fit that type; otherwise the pair is rejected exactly as without inference.
pub(super) fn anti_unify_with_inferred(
    left_src: &str,
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    max_params: usize,
    inferred_left: &BTreeMap<LiteralSpanKey, String>,
    inferred_right: &BTreeMap<LiteralSpanKey, String>,
) -> Result<AntiUnification, String> {
    if left.sig.variadic.is_some() {
        return Err("variadic functions cannot gain parameters".to_owned());
    }
    if self_references(left) || self_references(right) {
        return Err(
            "a function refers to itself, so recursion would lose the duplicate's literals"
                .to_owned(),
        );
    }
    if !body_retains_structure(&left.block.stmts) {
        return Err(
            "anti-unified body reduces to a trivial pass-through with no retained operations or control flow"
                .to_owned(),
        );
    }

    let left_sites = HoleSites::of_block(&left.block);
    let right_sites = HoleSites::of_block(&right.block);
    let mut taken = BTreeSet::new();
    idents_in(left.to_token_stream(), &mut taken);
    idents_in(right.to_token_stream(), &mut taken);
    let au = collect_literal_holes(LiteralHoleInput {
        left_src,
        left_stream: left.block.to_token_stream(),
        right_stream: right.block.to_token_stream(),
        left_sites: &left_sites,
        right_sites: &right_sites,
        max_params,
        inferred_left,
        inferred_right,
        closure_ctx: ClosureReturnContext::of_sigs(&left.sig, &right.sig),
        taken: &taken,
    })?;

    if au.holes.iter().any(|h| is_reference_type(&h.ty))
        && (!sig_safe_for_ref_hole(&left.sig) || !sig_safe_for_ref_hole(&right.sig))
    {
        return Err(
            "adding a reference parameter would break elided lifetimes in the return type"
                .to_owned(),
        );
    }

    Ok(au)
}

/// Anti-unify the differing literals of two alpha-equivalent block expressions (for
/// `--extract-blocks --parameterize`), avoiding `extra_taken` parameter names.
pub(super) fn anti_unify_expr_with_inferred(
    left_src: &str,
    left: &syn::Expr,
    right: &syn::Expr,
    max_params: usize,
    inferred_left: &BTreeMap<LiteralSpanKey, String>,
    inferred_right: &BTreeMap<LiteralSpanKey, String>,
    extra_taken: &BTreeSet<String>,
) -> Result<AntiUnification, String> {
    if !expr_retains_structure(left) {
        return Err(
            "anti-unified expression reduces to a trivial pass-through with no retained operations or control flow"
                .to_owned(),
        );
    }
    let left_sites = HoleSites::of_expr(left);
    let right_sites = HoleSites::of_expr(right);
    let mut taken = extra_taken.clone();
    idents_in(left.to_token_stream(), &mut taken);
    idents_in(right.to_token_stream(), &mut taken);
    collect_literal_holes(LiteralHoleInput {
        left_src,
        left_stream: left.to_token_stream(),
        right_stream: right.to_token_stream(),
        left_sites: &left_sites,
        right_sites: &right_sites,
        max_params,
        inferred_left,
        inferred_right,
        closure_ctx: ClosureReturnContext::default(),
        taken: &taken,
    })
}

/// Choose a helper name `<canon>_shared[_N]` that no identifier of the file uses and no
/// earlier action has planned.
pub(super) fn helper_name(
    canon: &syn::Ident,
    file_idents: &BTreeSet<String>,
    planned: &BTreeSet<String>,
) -> String {
    let base = format!("{}_shared", canon.unraw());
    let free = |n: &String| !file_idents.contains(n) && !planned.contains(n);
    if free(&base) {
        return base;
    }
    (1usize..)
        .map(|i| format!("{base}_{i}"))
        .find(free)
        .unwrap_or(base)
}

fn byte(src: &str, lc: LineColumn, what: &str) -> Result<usize, String> {
    line_col_to_byte_offset(src, lc).ok_or_else(|| format!("unable to map {what} offset"))
}

/// Render the private helper: the canonical function's exact source (from its first
/// signature token, so visibility is dropped) renamed to `name`, with one extra parameter
/// per hole and every canonical differing literal replaced by its parameter.
pub(super) fn render_helper(
    src: &str,
    func: &syn::ItemFn,
    name: &str,
    au: &AntiUnification,
    indent: &str,
) -> Result<String, String> {
    render_helper_with_vis(src, func, "", name, au, indent, &[])
}

/// Render a parameterized helper with explicit visibility (`""`, `"pub(crate)"`, or `"pub"`)
/// and optional non-overlapping extra byte-span rewrites (such as `std` -> `core` for
/// `#![no_std]` cross-crate targets).
pub(super) fn render_helper_with_vis(
    src: &str,
    func: &syn::ItemFn,
    vis: &str,
    name: &str,
    au: &AntiUnification,
    indent: &str,
    extra_edits: &[(usize, usize, String)],
) -> Result<String, String> {
    let extra = au
        .holes
        .iter()
        .map(|h| format!("{}: {}", h.name, h.ty))
        .collect::<Vec<_>>()
        .join(", ");
    let mut site_edits = au.site_edits()?;
    site_edits.extend(extra_edits.iter().cloned());
    render_rewritten_fn(
        src,
        func,
        &HelperShape {
            vis,
            name,
            generics: "",
            params: &extra,
            indent,
        },
        site_edits,
    )
}

/// Visibility, name, extra generic parameters, extra value parameters, and item indentation
/// of a synthesized helper.
struct HelperShape<'a> {
    /// Leading visibility keyword (`""` for private, `"pub(crate)"`, or `"pub"`).
    vis: &'a str,
    name: &'a str,
    /// Generic parameters appended to the function's list (empty for none).
    generics: &'a str,
    /// Value parameters appended to the function's inputs (empty for none).
    params: &'a str,
    indent: &'a str,
}

/// The canonical function's exact source from its first signature token (dropping
/// visibility) renamed to `shape.name`, with `extern` ABI stripped, `shape.generics` and
/// `shape.params` appended, `body_edits` (byte spans of `src`) applied, and prefixed by
/// its [`HELPER_ATTRS`] attributes.
fn render_rewritten_fn(
    src: &str,
    func: &syn::ItemFn,
    shape: &HelperShape<'_>,
    body_edits: Vec<(usize, usize, String)>,
) -> Result<String, String> {
    let sig_start = byte(src, first_sig_token_span(&func.sig).start(), "signature")?;
    let (_, block_end) = block_byte_span(src, &func.block)?;
    let extra = shape.params;

    let ident = &func.sig.ident;
    let close = func.sig.paren_token.span.close().start();
    let mut edits: Vec<(usize, usize, String)> = vec![(
        byte(src, ident.span().start(), "name")?,
        byte(src, ident.span().end(), "name")?,
        shape.name.to_owned(),
    )];
    if !extra.is_empty() {
        let params = if func.sig.inputs.is_empty() {
            extra.to_owned()
        } else if func.sig.inputs.trailing_punct() {
            format!(" {extra}")
        } else {
            format!(", {extra}")
        };
        let at = byte(src, close, "parameter list")?;
        edits.push((at, at, params));
    }
    if !shape.generics.is_empty() {
        let generics = &func.sig.generics;
        let insert = match &generics.gt_token {
            Some(gt) if generics.lt_token.is_some() => {
                let text = if generics.params.is_empty() || generics.params.trailing_punct() {
                    shape.generics.to_owned()
                } else {
                    format!(", {}", shape.generics)
                };
                (byte(src, gt.span.start(), "generic list")?, text)
            }
            _ => (
                byte(src, ident.span().end(), "name")?,
                format!("<{}>", shape.generics),
            ),
        };
        edits.push((insert.0, insert.0, insert.1));
    }
    if let Some(abi) = &func.sig.abi {
        // The helper is private and Rust-only; drop `extern "..."` so reference holes
        // never violate FFI ABI lints (`improper_ctypes_definitions`).
        edits.push((
            byte(src, abi.extern_token.span.start(), "abi")?,
            byte(src, func.sig.fn_token.span.start(), "fn keyword")?,
            String::new(),
        ));
    }
    edits.extend(body_edits);
    edits.sort_by_key(|&(start, end, _)| std::cmp::Reverse((start, end)));

    let mut text = src
        .get(sig_start..block_end)
        .ok_or_else(|| "function span is inconsistent".to_owned())?
        .to_owned();
    let mut prev_start = block_end;
    for (start, end, replacement) in edits {
        if start < sig_start || end > prev_start || start > end {
            return Err("helper rewrite spans overlap or leave the function".to_owned());
        }
        text.replace_range(start - sig_start..end - sig_start, &replacement);
        prev_start = start;
    }

    let mut attrs = String::new();
    for attr in &func.attrs {
        let copy = matches!(attr.style, syn::AttrStyle::Outer)
            && attr_name(attr).is_some_and(|n| HELPER_ATTRS.contains(&n.as_str()));
        if copy {
            let start = byte(src, attr.pound_token.span.start(), "attribute")?;
            let end = byte(src, attr.bracket_token.span.close().end(), "attribute")?;
            let chunk = src
                .get(start..end)
                .ok_or_else(|| "attribute span is inconsistent".to_owned())?;
            attrs.push_str(chunk);
            attrs.push('\n');
            attrs.push_str(shape.indent);
        }
    }
    if shape.vis.is_empty() {
        Ok(format!("{attrs}{text}"))
    } else {
        Ok(format!("{attrs}{} {text}", shape.vis))
    }
}

// ---------------------------------------------------------------------------
// Byte-span helpers (shared with block extraction)
// ---------------------------------------------------------------------------

/// `(line, column)` of a token position, as reported by `proc_macro2` span locations.
pub(super) type Pos = (usize, usize);

/// Positions of the first token's start and the last token's end of `node`.
pub(super) fn node_pos_span<T: ToTokens>(node: &T) -> Option<(Pos, Pos)> {
    let mut tokens = node.to_token_stream().into_iter();
    let first = tokens.next()?;
    let last = tokens.last().unwrap_or_else(|| first.clone());
    let (start, end) = (first.span().start(), last.span().end());
    Some(((start.line, start.column), (end.line, end.column)))
}

/// Byte offset of `pos` in `src`.
pub(super) fn pos_byte(src: &str, pos: Pos) -> Result<usize, String> {
    line_col_to_byte_offset(
        src,
        LineColumn {
            line: pos.0,
            column: pos.1,
        },
    )
    .ok_or_else(|| format!("unable to map source position {}:{}", pos.0, pos.1))
}

/// Byte span `[start, end)` of `node` in `src`.
pub(super) fn node_byte_span<T: ToTokens>(src: &str, node: &T) -> Result<(usize, usize), String> {
    let (start, end) = node_pos_span(node).ok_or_else(|| "syntax node has no tokens".to_owned())?;
    let (start, end) = (pos_byte(src, start)?, pos_byte(src, end)?);
    if start > end {
        return Err(format!("inverted syntax node span {start}..{end}"));
    }
    Ok((start, end))
}

/// Apply non-overlapping `(start_byte, end_byte, replacement)` edits to `src`.
pub(super) fn apply_byte_edits(
    src: &str,
    mut edits: Vec<(usize, usize, String)>,
) -> Result<String, String> {
    edits.sort_by_key(|&(start, end, _)| std::cmp::Reverse((start, end)));
    let mut out = src.to_owned();
    let mut prev_start = src.len();
    for (start, end, replacement) in edits {
        if start > end
            || end > prev_start
            || !src.is_char_boundary(start)
            || !src.is_char_boundary(end)
        {
            return Err(format!(
                "byte edit {start}..{end} overlaps another edit or splits a character"
            ));
        }
        out.replace_range(start..end, &replacement);
        prev_start = start;
    }
    Ok(out)
}

/// Apply `edits` (byte spans of `src` inside `range`) to the `range` slice of `src`.
fn apply_edits_in(
    src: &str,
    range: (usize, usize),
    edits: Vec<(usize, usize, String)>,
) -> Result<String, String> {
    let slice = src
        .get(range.0..range.1)
        .ok_or_else(|| "function span is inconsistent".to_owned())?;
    let shifted = edits
        .into_iter()
        .map(|(start, end, text)| {
            if start < range.0 || end > range.1 {
                Err("rewrite span leaves the function".to_owned())
            } else {
                Ok((start - range.0, end - range.0, text))
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    apply_byte_edits(slice, shifted)
}

/// Single-segment local identifier of a path expression (`x`, never `a::x` or `x::<T>`).
pub(super) fn path_ident(path: &syn::ExprPath) -> Option<&syn::Ident> {
    if path.qself.is_some() || path.path.leading_colon.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let seg = path.path.segments.first()?;
    matches!(seg.arguments, syn::PathArguments::None).then_some(&seg.ident)
}

/// [`path_ident`] of `expr` when it is a plain path expression.
pub(super) fn direct_ident(expr: &syn::Expr) -> Option<&syn::Ident> {
    match expr {
        syn::Expr::Path(path) => path_ident(path),
        _ => None,
    }
}

/// Whether `op` is a compound assignment (`+=`, `<<=`, ...).
pub(super) fn is_compound_assign(op: &syn::BinOp) -> bool {
    use syn::BinOp;
    matches!(
        op,
        BinOp::AddAssign(_)
            | BinOp::SubAssign(_)
            | BinOp::MulAssign(_)
            | BinOp::DivAssign(_)
            | BinOp::RemAssign(_)
            | BinOp::BitXorAssign(_)
            | BinOp::BitAndAssign(_)
            | BinOp::BitOrAssign(_)
            | BinOp::ShlAssign(_)
            | BinOp::ShrAssign(_)
    )
}

/// Single-identifier primitive scalar type name (`u64`, `bool`, ...), excluding unsized `str`.
pub(super) fn primitive_type_name(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Paren(p) => primitive_type_name(&p.elem),
        syn::Type::Group(g) => primitive_type_name(&g.elem),
        syn::Type::Path(p)
            if p.qself.is_none()
                && p.path.leading_colon.is_none()
                && p.path.segments.len() == 1 =>
        {
            let seg = p.path.segments.first()?;
            let name = seg.ident.unraw().to_string();
            (matches!(seg.arguments, syn::PathArguments::None)
                && name != "str"
                && PRIMITIVE_TYPES.contains(&name.as_str()))
            .then_some(name)
        }
        _ => None,
    }
}

/// `n` names `{prefix}{sep}{i}` unused in `taken`, growing `prefix` with `_` until free.
fn fresh_names(taken: &BTreeSet<String>, base: &str, sep: &str, n: usize) -> Vec<String> {
    let mut prefix = base.to_owned();
    while (0..n).any(|i| taken.contains(&format!("{prefix}{sep}{i}"))) {
        prefix.push('_');
    }
    (0..n).map(|i| format!("{prefix}{sep}{i}")).collect()
}

// ---------------------------------------------------------------------------
// Operator / predicate closure lifting
// ---------------------------------------------------------------------------

/// Primitive methods `fn(self, Self) -> Self` whose swap is lifted into a closure.
const BINARY_SELF_METHODS: &[&str] = &[
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "wrapping_div",
    "wrapping_rem",
    "saturating_add",
    "saturating_sub",
    "saturating_mul",
    "saturating_div",
    "min",
    "max",
];

/// Primitive predicate methods (`fn(self) -> bool` / `fn(&self) -> bool`) whose swap is
/// lifted into a closure.
const PREDICATE_METHODS: &[&str] = &[
    "is_ascii",
    "is_ascii_alphabetic",
    "is_ascii_alphanumeric",
    "is_ascii_control",
    "is_ascii_digit",
    "is_ascii_graphic",
    "is_ascii_hexdigit",
    "is_ascii_lowercase",
    "is_ascii_punctuation",
    "is_ascii_uppercase",
    "is_ascii_whitespace",
    "is_alphabetic",
    "is_alphanumeric",
    "is_control",
    "is_lowercase",
    "is_numeric",
    "is_uppercase",
    "is_whitespace",
    "is_power_of_two",
    "is_positive",
    "is_negative",
    "is_finite",
    "is_infinite",
    "is_nan",
    "is_normal",
    "is_sign_positive",
    "is_sign_negative",
];

/// One lifted operator/method difference: a generic closure parameter of the helper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiftedOp {
    /// Generic type parameter name (`F`, or `F0`, `F1`, ... for several).
    pub generic: String,
    /// Value parameter name (`op_0`, ...).
    pub param: String,
    /// `Fn(..) -> ..` bound of the generic parameter.
    pub bound: String,
    /// Non-capturing closure passed by the canonical function.
    pub left_closure: String,
    /// Non-capturing closure passed by the duplicate function.
    pub right_closure: String,
}

/// A same-file function pair rewritten into one generic private helper taking closure
/// parameters plus two delegating wrappers.
#[derive(Debug, Clone)]
pub struct ClosureUnification {
    pub helper_name: String,
    /// Rendered helper item (inserted before the canonical function).
    pub helper: String,
    pub ops: Vec<LiftedOp>,
    /// Delegation call forming the canonical function's new body.
    pub left_call: String,
    /// Delegation call forming the duplicate function's new body.
    pub right_call: String,
    /// `(start_byte, end_byte, replacement)` edits of the file source.
    pub edits: Vec<(usize, usize, String)>,
    /// The file source with `edits` applied (verified to parse).
    pub rewritten: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BinKind {
    Arith,
    Shift,
    Compare,
}

/// Eagerly evaluated binary operators that may be lifted (never short-circuiting `&&`/`||`
/// or place-mutating compound assignments).
fn liftable_bin_op(op: &syn::BinOp) -> Option<BinKind> {
    use syn::BinOp;
    match op {
        BinOp::Add(_)
        | BinOp::Sub(_)
        | BinOp::Mul(_)
        | BinOp::Div(_)
        | BinOp::Rem(_)
        | BinOp::BitXor(_)
        | BinOp::BitAnd(_)
        | BinOp::BitOr(_) => Some(BinKind::Arith),
        BinOp::Shl(_) | BinOp::Shr(_) => Some(BinKind::Shift),
        BinOp::Eq(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Ne(_) | BinOp::Ge(_) | BinOp::Gt(_) => {
            Some(BinKind::Compare)
        }
        _ => None,
    }
}

/// A liftable binary operator, binary `Self` method, or predicate method call.
enum OpShape<'a> {
    Binary {
        op: String,
        kind: BinKind,
        lhs: &'a syn::Expr,
        rhs: &'a syn::Expr,
    },
    Method {
        name: String,
        recv: &'a syn::Expr,
        arg: &'a syn::Expr,
    },
    Predicate {
        name: String,
        recv: &'a syn::Expr,
    },
}

impl<'a> OpShape<'a> {
    fn of(expr: &'a syn::Expr) -> Option<Self> {
        match expr {
            syn::Expr::Binary(b) if b.attrs.is_empty() => Some(Self::Binary {
                kind: liftable_bin_op(&b.op)?,
                op: b.op.to_token_stream().to_string(),
                lhs: &b.left,
                rhs: &b.right,
            }),
            syn::Expr::MethodCall(m) if m.attrs.is_empty() && m.turbofish.is_none() => {
                let name = m.method.unraw().to_string();
                match (m.args.len(), m.args.first()) {
                    (1, Some(arg)) if BINARY_SELF_METHODS.contains(&name.as_str()) => {
                        Some(Self::Method {
                            name,
                            recv: &m.receiver,
                            arg,
                        })
                    }
                    (0, _) if PREDICATE_METHODS.contains(&name.as_str()) => Some(Self::Predicate {
                        name,
                        recv: &m.receiver,
                    }),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Non-capturing closure performing exactly this operation on its arguments.
    fn closure(&self) -> String {
        match self {
            Self::Binary { op, .. } => format!("|a, b| a {op} b"),
            Self::Method { name, .. } => format!("|a, b| a.{name}(b)"),
            Self::Predicate { name, .. } => format!("|a| a.{name}()"),
        }
    }

    /// Operands in evaluation order (they stay in the helper body as closure arguments).
    fn operands(&self) -> Vec<&'a syn::Expr> {
        match self {
            Self::Binary { lhs, rhs, .. } => vec![lhs, rhs],
            Self::Method { recv, arg, .. } => vec![recv, arg],
            Self::Predicate { recv, .. } => vec![recv],
        }
    }
}

/// Statically known type of a scalar expression.
#[derive(Debug, Clone, PartialEq, Eq)]
enum ExprTy {
    Known(String),
    /// Unsuffixed integer literal (type taken from context).
    IntLit,
    /// Unsuffixed float literal (type taken from context).
    FloatLit,
    Unknown,
}

fn is_float_type(ty: &str) -> bool {
    matches!(ty, "f32" | "f64")
}

/// Shared operand type of a same-typed binary operation, adopting a known type for an
/// unsuffixed literal of the matching kind.
fn unify_operands(a: ExprTy, b: ExprTy) -> Option<String> {
    match (a, b) {
        (ExprTy::Known(x), ExprTy::Known(y)) if x == y => Some(x),
        (ExprTy::Known(x), ExprTy::IntLit) | (ExprTy::IntLit, ExprTy::Known(x))
            if is_int_type(&x) =>
        {
            Some(x)
        }
        (ExprTy::Known(x), ExprTy::FloatLit) | (ExprTy::FloatLit, ExprTy::Known(x))
            if is_float_type(&x) =>
        {
            Some(x)
        }
        _ => None,
    }
}

/// Argument and return types of a lifted operation.
#[derive(Debug, Clone, PartialEq, Eq)]
struct SiteSig {
    args: Vec<String>,
    ret: String,
}

impl SiteSig {
    fn bound(&self) -> String {
        format!("Fn({}) -> {}", self.args.join(", "), self.ret)
    }
}

/// Counts every binding of a function and records primitive-typed simple `let`s.
#[derive(Default)]
struct BindingCounter {
    counts: BTreeMap<String, usize>,
    typed: BTreeMap<String, String>,
}

impl<'ast> Visit<'ast> for BindingCounter {
    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        *self
            .counts
            .entry(node.ident.unraw().to_string())
            .or_default() += 1;
        syn::visit::visit_pat_ident(self, node);
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if let syn::Pat::Type(pt) = &node.pat
            && let syn::Pat::Ident(pi) = pt.pat.as_ref()
            && pi.by_ref.is_none()
            && pi.subpat.is_none()
            && let Some(ty) = primitive_type_name(&pt.ty)
        {
            self.typed.insert(pi.ident.unraw().to_string(), ty);
        }
        syn::visit::visit_local(self, node);
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}
}

/// Primitive-typed variables of one function: parameters and explicitly typed `let`s
/// whose name is bound exactly once in the whole function (so every use resolves to it).
struct PrimEnv {
    vars: BTreeMap<String, String>,
}

impl PrimEnv {
    fn of(func: &syn::ItemFn) -> Self {
        let mut counter = BindingCounter::default();
        for input in &func.sig.inputs {
            if let syn::FnArg::Typed(pt) = input {
                if let syn::Pat::Ident(pi) = pt.pat.as_ref()
                    && pi.by_ref.is_none()
                    && pi.subpat.is_none()
                    && let Some(ty) = primitive_type_name(&pt.ty)
                {
                    counter.typed.insert(pi.ident.unraw().to_string(), ty);
                }
                counter.visit_pat(&pt.pat);
            }
        }
        counter.visit_block(&func.block);
        let BindingCounter { counts, typed } = counter;
        let vars = typed
            .into_iter()
            .filter(|(name, _)| counts.get(name) == Some(&1))
            .collect();
        Self { vars }
    }

    fn type_of(&self, expr: &syn::Expr) -> ExprTy {
        use syn::{Expr, Lit};
        match expr {
            Expr::Lit(l) => match &l.lit {
                Lit::Int(i) if i.suffix().is_empty() => ExprTy::IntLit,
                Lit::Int(i) => ExprTy::Known(i.suffix().to_owned()),
                Lit::Float(f) if f.suffix().is_empty() => ExprTy::FloatLit,
                Lit::Float(f) => ExprTy::Known(f.suffix().to_owned()),
                Lit::Bool(_) => ExprTy::Known("bool".to_owned()),
                Lit::Char(_) => ExprTy::Known("char".to_owned()),
                Lit::Byte(_) => ExprTy::Known("u8".to_owned()),
                _ => ExprTy::Unknown,
            },
            Expr::Path(_) => direct_ident(expr)
                .and_then(|id| self.vars.get(&id.unraw().to_string()))
                .map_or(ExprTy::Unknown, |ty| ExprTy::Known(ty.clone())),
            Expr::Paren(p) => self.type_of(&p.expr),
            Expr::Group(g) => self.type_of(&g.expr),
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_) | syn::UnOp::Not(_)) => {
                self.type_of(&u.expr)
            }
            Expr::Cast(c) => primitive_type_name(&c.ty).map_or(ExprTy::Unknown, ExprTy::Known),
            _ => OpShape::of(expr)
                .and_then(|shape| self.site_sig(&shape).ok())
                .map_or(ExprTy::Unknown, |sig| ExprTy::Known(sig.ret)),
        }
    }

    fn site_sig(&self, shape: &OpShape<'_>) -> Result<SiteSig, String> {
        let unknown = |e: &syn::Expr| {
            format!(
                "operand `{}` has no provable primitive type",
                e.to_token_stream()
            )
        };
        match shape {
            OpShape::Binary {
                kind: BinKind::Shift,
                lhs,
                rhs,
                ..
            } => {
                let ExprTy::Known(lt) = self.type_of(lhs) else {
                    return Err(unknown(lhs));
                };
                let rt = match self.type_of(rhs) {
                    ExprTy::Known(t) => t,
                    // Shift amounts are never unified with the shifted operand.
                    ExprTy::IntLit => "i32".to_owned(),
                    _ => return Err(unknown(rhs)),
                };
                if !is_int_type(&lt) || !is_int_type(&rt) {
                    return Err(format!("shift operands `{lt}` / `{rt}` are not integers"));
                }
                Ok(SiteSig {
                    args: vec![lt.clone(), rt],
                    ret: lt,
                })
            }
            OpShape::Binary { kind, lhs, rhs, .. } => {
                let ty = unify_operands(self.type_of(lhs), self.type_of(rhs)).ok_or_else(|| {
                    format!(
                        "operands `{}` and `{}` have no provable shared primitive type",
                        lhs.to_token_stream(),
                        rhs.to_token_stream()
                    )
                })?;
                let ret = if *kind == BinKind::Compare {
                    "bool".to_owned()
                } else {
                    ty.clone()
                };
                Ok(SiteSig {
                    args: vec![ty.clone(), ty],
                    ret,
                })
            }
            OpShape::Method { recv, arg, .. } => {
                let ExprTy::Known(ty) = self.type_of(recv) else {
                    return Err(unknown(recv));
                };
                if unify_operands(ExprTy::Known(ty.clone()), self.type_of(arg)).as_deref()
                    != Some(ty.as_str())
                {
                    return Err(unknown(arg));
                }
                Ok(SiteSig {
                    args: vec![ty.clone(), ty.clone()],
                    ret: ty,
                })
            }
            OpShape::Predicate { recv, .. } => {
                let ExprTy::Known(ty) = self.type_of(recv) else {
                    return Err(unknown(recv));
                };
                Ok(SiteSig {
                    args: vec![ty],
                    ret: "bool".to_owned(),
                })
            }
        }
    }
}

/// Every expression of a body in pre-order, flagged when it sits in a context a closure
/// parameter cannot reach (closure, const/async block, pattern, type, array length,
/// nested item, or attribute).
#[derive(Default)]
struct ExprOrder<'ast> {
    forbidden: usize,
    exprs: Vec<(&'ast syn::Expr, bool)>,
}

impl<'ast> ExprOrder<'ast> {
    fn of(block: &'ast syn::Block) -> Vec<(&'ast syn::Expr, bool)> {
        let mut scan = Self::default();
        scan.visit_block(block);
        scan.exprs
    }

    fn forbid(&mut self, f: impl FnOnce(&mut Self)) {
        self.forbidden += 1;
        f(self);
        self.forbidden -= 1;
    }
}

impl<'ast> Visit<'ast> for ExprOrder<'ast> {
    fn visit_expr(&mut self, node: &'ast syn::Expr) {
        self.exprs.push((node, self.forbidden > 0));
        syn::visit::visit_expr(self, node);
    }

    fn visit_pat(&mut self, node: &'ast syn::Pat) {
        self.forbid(|s| syn::visit::visit_pat(s, node));
    }

    fn visit_type(&mut self, node: &'ast syn::Type) {
        self.forbid(|s| syn::visit::visit_type(s, node));
    }

    fn visit_item(&mut self, node: &'ast syn::Item) {
        self.forbid(|s| syn::visit::visit_item(s, node));
    }

    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        self.forbid(|s| syn::visit::visit_attribute(s, node));
    }

    fn visit_generic_argument(&mut self, node: &'ast syn::GenericArgument) {
        self.forbid(|s| syn::visit::visit_generic_argument(s, node));
    }

    fn visit_expr_const(&mut self, node: &'ast syn::ExprConst) {
        self.forbid(|s| syn::visit::visit_expr_const(s, node));
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.forbid(|s| syn::visit::visit_expr_closure(s, node));
    }

    fn visit_expr_async(&mut self, node: &'ast syn::ExprAsync) {
        self.forbid(|s| syn::visit::visit_expr_async(s, node));
    }

    fn visit_expr_repeat(&mut self, node: &'ast syn::ExprRepeat) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_expr(&node.expr);
        self.forbid(|s| s.visit_expr(&node.len));
    }
}

/// Rejects operands that would move control flow, suspension, or mutable borrows into a
/// lifted call's argument list.
#[derive(Default)]
struct OperandScan {
    violation: Option<&'static str>,
}

impl<'ast> Visit<'ast> for OperandScan {
    fn visit_expr(&mut self, node: &'ast syn::Expr) {
        use syn::Expr;
        let bad = match node {
            Expr::Return(_) => Some("`return`"),
            Expr::Break(_) => Some("`break`"),
            Expr::Continue(_) => Some("`continue`"),
            Expr::Try(_) => Some("`?`"),
            Expr::Await(_) => Some("`.await`"),
            Expr::Yield(_) => Some("`yield`"),
            Expr::Closure(_) => Some("a closure"),
            Expr::Async(_) => Some("an async block"),
            Expr::Macro(_) => Some("a macro"),
            Expr::Assign(_) => Some("an assignment"),
            Expr::Binary(b) if is_compound_assign(&b.op) => Some("a compound assignment"),
            Expr::Reference(r) if r.mutability.is_some() => Some("a `&mut` borrow"),
            _ => None,
        };
        if let Some(bad) = bad {
            self.violation.get_or_insert(bad);
            return;
        }
        syn::visit::visit_expr(self, node);
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {
        self.violation.get_or_insert("a nested item");
    }
}

fn check_operand(expr: &syn::Expr) -> Result<(), String> {
    let mut scan = OperandScan::default();
    scan.visit_expr(expr);
    match scan.violation {
        Some(bad) => Err(format!(
            "operand `{}` of a differing operation contains {bad}",
            expr.to_token_stream()
        )),
        None => Ok(()),
    }
}

/// Signature restrictions for gaining generic closure parameters.
fn check_closure_signature(func: &syn::ItemFn) -> Result<(), String> {
    let sig = &func.sig;
    let name = &sig.ident;
    if sig.constness.is_some() {
        return Err(format!(
            "`{name}` is a `const fn`, which cannot call a closure parameter"
        ));
    }
    if sig.asyncness.is_some() {
        return Err(format!(
            "`{name}` is an `async fn`; lifted closures are only planned for synchronous functions"
        ));
    }
    if sig.variadic.is_some() {
        return Err("variadic functions cannot gain parameters".to_owned());
    }
    if sig
        .generics
        .params
        .iter()
        .any(|p| !matches!(p, syn::GenericParam::Lifetime(_)))
    {
        return Err(format!(
            "`{name}` has type or const generics, whose explicit turbofish could not name the inferred closure type"
        ));
    }
    Ok(())
}

/// One aligned differing operation of the two bodies.
struct LiftSite<'a> {
    left: &'a syn::Expr,
    right: &'a syn::Expr,
    left_shape: OpShape<'a>,
    right_shape: OpShape<'a>,
    op: usize,
}

/// `(start, end, "callee(<operand sources>)")` replacing the site `expr` in `src`.
fn site_call(
    src: &str,
    expr: &syn::Expr,
    shape: &OpShape<'_>,
    callee: &str,
) -> Result<(usize, usize, String), String> {
    let (start, end) = node_byte_span(src, expr)?;
    let args = shape
        .operands()
        .into_iter()
        .map(|operand| {
            let (s, e) = node_byte_span(src, operand)?;
            src.get(s..e)
                .map(str::to_owned)
                .ok_or_else(|| "operand span is inconsistent".to_owned())
        })
        .collect::<Result<Vec<_>, String>>()?
        .join(", ");
    Ok((start, end, format!("{callee}({args})")))
}

/// Byte range of a module-level function item: first attribute/visibility through body.
fn fn_range(src: &str, func: &syn::ItemFn) -> Result<(usize, usize), String> {
    let start = fn_item_start_byte(src, &func.attrs, &func.vis, &func.sig)?;
    let (_, end) = block_byte_span(src, &func.block)?;
    Ok((start, end))
}

/// Lift the differing operations of two same-file functions into closure parameters.
///
/// `left` (canonical) and `right` must both be parsed from `src` (the source of `file`),
/// have identical signatures up to parameter names, and differ only at 1..=`max_params`
/// distinct pairs of eagerly evaluated binary operators (`a + b` vs `a * b`), binary
/// primitive `Self` methods (`a.wrapping_add(b)` vs `a.wrapping_sub(b)`), or primitive
/// predicate methods (`c.is_ascii_digit()` vs `c.is_ascii_alphabetic()`) whose operands
/// have provable primitive types. The result inserts a private helper
/// `fn <canon>_shared<F: Fn(..) -> ..>(<params>, op_0: F) -> <ret>` before `left` and
/// rewrites both bodies to delegate with a non-capturing closure.
///
/// Rejected: sites inside closures, const/async blocks, patterns, types, or macro inputs;
/// operands containing `return`/`break`/`continue`/`?`/`.await`/closures/`&mut` borrows;
/// nested sites; operands of unknown type; any other body difference (checked by strict
/// alpha-equivalence after substituting a shared placeholder at every site); `const`,
/// `async`, type-generic, and self-recursive functions.
pub fn anti_unify_with_closures(
    src: &str,
    file: &syn::File,
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    max_params: usize,
) -> Result<ClosureUnification, String> {
    check_closure_signature(left)?;
    check_closure_signature(right)?;
    if self_references(left) || self_references(right) {
        return Err(
            "a function refers to itself, so recursion inside the helper would call the wrong wrapper"
                .to_owned(),
        );
    }
    let left_range = fn_range(src, left)?;
    let right_range = fn_range(src, right)?;
    if left_range.0 < right_range.1 && right_range.0 < left_range.1 {
        return Err("the two functions overlap".to_owned());
    }

    let (left_env, right_env) = (PrimEnv::of(left), PrimEnv::of(right));
    let left_exprs = ExprOrder::of(&left.block);
    let right_exprs = ExprOrder::of(&right.block);
    if left_exprs.len() != right_exprs.len() {
        return Err("bodies differ beyond operator, method, or predicate swaps".to_owned());
    }

    let mut ops: Vec<(String, String, SiteSig)> = Vec::new();
    let mut sites: Vec<LiftSite<'_>> = Vec::new();
    for (&(le, l_forbidden), &(re, r_forbidden)) in left_exprs.iter().zip(&right_exprs) {
        let (Some(ls), Some(rs)) = (OpShape::of(le), OpShape::of(re)) else {
            continue;
        };
        let (lc, rc) = (ls.closure(), rs.closure());
        if lc == rc {
            continue;
        }
        if l_forbidden || r_forbidden {
            return Err(format!(
                "differing operation `{lc}` vs `{rc}` lives inside a closure, const/async block, pattern, type, or nested item"
            ));
        }
        let (lsig, rsig) = (left_env.site_sig(&ls)?, right_env.site_sig(&rs)?);
        if lsig != rsig {
            return Err(format!(
                "differing operations `{lc}` vs `{rc}` have different signatures `{}` vs `{}`",
                lsig.bound(),
                rsig.bound()
            ));
        }
        for operand in ls.operands().into_iter().chain(rs.operands()) {
            check_operand(operand)?;
        }
        let op = match ops
            .iter()
            .position(|(l, r, sig)| *l == lc && *r == rc && *sig == lsig)
        {
            Some(idx) => idx,
            None => {
                ops.push((lc, rc, lsig));
                ops.len() - 1
            }
        };
        sites.push(LiftSite {
            left: le,
            right: re,
            left_shape: ls,
            right_shape: rs,
            op,
        });
    }
    if ops.is_empty() {
        return Err("no differing operator, binary method, or predicate method to lift".to_owned());
    }
    if ops.len() > max_params {
        return Err(format!(
            "{} distinct differing operations exceed the limit of {max_params} closure parameters",
            ops.len()
        ));
    }
    for pick_left in [true, false] {
        let mut spans = sites
            .iter()
            .map(|s| node_byte_span(src, if pick_left { s.left } else { s.right }))
            .collect::<Result<Vec<_>, String>>()?;
        spans.sort_unstable();
        if spans.windows(2).any(|w| w[1].0 < w[0].1) {
            return Err("differing operations are nested inside each other".to_owned());
        }
    }

    // Everything except the sites must be strictly alpha-equivalent: substitute one shared
    // placeholder call per lifted operation and compare the probes.
    let taken = file_idents(file);
    let placeholders = fresh_names(&taken, "__vein_lift", "_", ops.len());
    let probe = |func: &syn::ItemFn, range, pick_left: bool| -> Result<syn::ItemFn, String> {
        let edits = sites
            .iter()
            .map(|s| {
                let callee = placeholders
                    .get(s.op)
                    .ok_or_else(|| "lifted operation index out of range".to_owned())?;
                if pick_left {
                    site_call(src, s.left, &s.left_shape, callee)
                } else {
                    site_call(src, s.right, &s.right_shape, callee)
                }
            })
            .collect::<Result<Vec<_>, String>>()?;
        let text = apply_edits_in(src, range, edits)?;
        syn::parse_str::<syn::ItemFn>(&text)
            .map_err(|e| format!("lifted probe of `{}` does not parse: {e}", func.sig.ident))
    };
    let env = FileImportEnv::from_file(file).pattern_env();
    match check_strict_alpha_equivalence(
        &probe(left, left_range, true)?,
        &env,
        &probe(right, right_range, false)?,
        &env,
    ) {
        EquivalenceCheck::StrictMatch => {}
        EquivalenceCheck::LiteralOnlyDivergence(_) => {
            return Err("literals also differ besides the lifted operations".to_owned());
        }
        EquivalenceCheck::NotEquivalent(reason) => return Err(reason),
    }

    let name = helper_name(&left.sig.ident, &taken, &BTreeSet::new());
    let params = fresh_names(&taken, "op", "_", ops.len());
    let generics = if ops.len() == 1 && !taken.contains("F") {
        vec!["F".to_owned()]
    } else {
        fresh_names(&taken, "F", "", ops.len())
    };
    let lifted: Vec<LiftedOp> = ops
        .into_iter()
        .zip(params)
        .zip(generics)
        .map(
            |(((left_closure, right_closure, sig), param), generic)| LiftedOp {
                generic,
                param,
                bound: sig.bound(),
                left_closure,
                right_closure,
            },
        )
        .collect();

    let generic_list = lifted
        .iter()
        .map(|op| format!("{}: {}", op.generic, op.bound))
        .collect::<Vec<_>>()
        .join(", ");
    let param_list = lifted
        .iter()
        .map(|op| format!("{}: {}", op.param, op.generic))
        .collect::<Vec<_>>()
        .join(", ");
    let insert_at = left_range.0;
    let indent = line_indent_at_offset(src, insert_at);
    let body_edits = sites
        .iter()
        .map(|s| {
            let op = lifted
                .get(s.op)
                .ok_or_else(|| "lifted operation index out of range".to_owned())?;
            site_call(src, s.left, &s.left_shape, &op.param)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let helper = render_rewritten_fn(
        src,
        left,
        &HelperShape {
            vis: "",
            name: &name,
            generics: &generic_list,
            params: &param_list,
            indent: &indent,
        },
        body_edits,
    )?;
    syn::parse_str::<syn::ItemFn>(&helper)
        .map_err(|e| format!("synthesized helper `{name}` does not parse: {e}"))?;

    let path = format!("self::{name}");
    let left_closures: Vec<String> = lifted.iter().map(|op| op.left_closure.clone()).collect();
    let right_closures: Vec<String> = lifted.iter().map(|op| op.right_closure.clone()).collect();
    let left_call = build_delegation_call(&path, &left.sig, &[], &left_closures)?;
    let right_call = build_delegation_call(&path, &right.sig, &[], &right_closures)?;

    let mut edits = vec![(insert_at, insert_at, format!("{helper}\n\n{indent}"))];
    for (func, call) in [(left, &left_call), (right, &right_call)] {
        let (start, end) = block_byte_span(src, &func.block)?;
        let body_indent = line_indent_at_offset(src, start);
        edits.push((
            start,
            end,
            format!("{{\n{body_indent}    {call}\n{body_indent}}}"),
        ));
    }
    let rewritten = apply_byte_edits(src, edits.clone())?;
    syn::parse_file(&rewritten).map_err(|e| format!("rewritten file does not parse: {e}"))?;

    Ok(ClosureUnification {
        helper_name: name,
        helper,
        ops: lifted,
        left_call,
        right_call,
        edits,
        rewritten,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fns(src: &str) -> (syn::ItemFn, syn::ItemFn) {
        let file = syn::parse_file(src).unwrap();
        let mut it = file.items.into_iter().filter_map(|i| match i {
            syn::Item::Fn(f) => Some(f),
            _ => None,
        });
        (it.next().unwrap(), it.next().unwrap())
    }

    fn unify(src: &str, max: usize) -> Result<AntiUnification, String> {
        let (l, r) = fns(src);
        anti_unify(src, &l, &r, max)
    }

    #[test]
    fn string_holes_are_typed_and_deduplicated() {
        let src = "fn a(x: u8) -> &'static str { if x == 0 { return \"empty\"; } if x == 1 { return \"empty\"; } \"zero\" }\nfn b(y: u8) -> &'static str { if y == 0 { return \"missing\"; } if y == 1 { return \"missing\"; } \"blank\" }\n";
        let au = unify(src, 4).unwrap();
        assert_eq!(au.holes.len(), 2);
        assert_eq!(au.holes[0].ty, "&'static str");
        assert_eq!(au.left_args(), vec!["\"empty\"", "\"zero\""]);
        assert_eq!(au.right_args(), vec!["\"missing\"", "\"blank\""]);
        assert_eq!(au.left_sites.len(), 3);
        let (l, _) = fns(src);
        let helper = render_helper(src, &l, "a_shared", &au, "").unwrap();
        assert!(
            helper.starts_with("fn a_shared(x: u8, param_0: &'static str, param_1: &'static str)"),
            "{helper}"
        );
        assert!(!helper.contains('"'), "{helper}");
        assert!(syn::parse_str::<syn::ItemFn>(&helper).is_ok());
    }

    #[test]
    fn suffixed_numbers_chars_and_bytes_get_exact_types() {
        let src = "fn a(x: u64) -> u64 { let c = 'a'; let d = b'q'; x.wrapping_mul(7u64).wrapping_add(c as u64 + d as u64) + 1.5f64 as u64 }\nfn b(y: u64) -> u64 { let c = 'z'; let d = b'r'; y.wrapping_mul(9u64).wrapping_add(c as u64 + d as u64) + 2.5f64 as u64 }\n";
        let au = unify(src, 8).unwrap();
        let tys: Vec<&str> = au.holes.iter().map(|h| h.ty.as_str()).collect();
        assert_eq!(tys, vec!["char", "u8", "u64", "f64"]);
    }

    #[test]
    fn unsafe_holes_are_rejected() {
        let cases = [
            // unsuffixed integers
            "fn a(x: u64) -> u64 { x + 1 }\nfn b(y: u64) -> u64 { y + 2 }\n",
            // mismatched suffixes
            "fn a(x: u64) -> u64 { x + 1u64 as u64 + 1u8 as u64 }\nfn b(y: u64) -> u64 { y + 1u64 as u64 + 2u16 as u64 }\n",
            // mixed kinds
            "fn a() -> usize { \"ab\".len() }\nfn b() -> usize { 'c'.len_utf8() }\n",
            // match pattern
            "fn a(x: &str) -> u8 { match x { \"p\" => 1u8, _ => 0u8 } }\nfn b(y: &str) -> u8 { match y { \"q\" => 1u8, _ => 0u8 } }\n",
            // macro input
            "fn a() -> String { format!(\"{}\", \"p\") }\nfn b() -> String { format!(\"{}\", \"q\") }\n",
            // array length
            "fn a() -> usize { [0u8; 3usize].len() }\nfn b() -> usize { [0u8; 4usize].len() }\n",
            // borrowed literal (static promotion) — `&`/`&mut` and `by_ref` pattern bindings
            "fn a() -> &'static u8 { &1u8 }\nfn b() -> &'static u8 { &2u8 }\n",
            "fn a() -> &'static [&'static str] { &[\"alpha\"] }\nfn b() -> &'static [&'static str] { &[\"beta\"] }\n",
            "fn a() -> &'static &'static str { &\"alpha\" }\nfn b() -> &'static &'static str { &\"beta\" }\n",
            "fn a() -> &'static &'static [u8; 3] { &b\"abc\" }\nfn b() -> &'static &'static [u8; 3] { &b\"def\" }\n",
            "fn a() -> &'static &'static str { let ref s = \"alpha\"; s }\nfn b() -> &'static &'static str { let ref s = \"beta\"; s }\n",
            "fn a() -> &'static &'static str { match \"alpha\" { ref s => s } }\nfn b() -> &'static &'static str { match \"beta\" { ref s => s } }\n",
            "fn a() -> &'static &'static str { if let ref s = \"alpha\" { return s; } unreachable!() }\nfn b() -> &'static &'static str { if let ref s = \"beta\" { return s; } unreachable!() }\n",
            "fn a() -> &'static &'static str { let (ref s, _) = (\"alpha\", 1u8); s }\nfn b() -> &'static &'static str { let (ref s, _) = (\"beta\", 1u8); s }\n",
            // closure capture that breaks bare `fn(...)` coercion or escapes as a non-`move` borrow
            "fn a() -> fn() -> u8 { move || 1u8 }\nfn b() -> fn() -> u8 { move || 2u8 }\n",
            "fn a() -> Option<fn() -> u8> { Some(|| 1u8) }\nfn b() -> Option<fn() -> u8> { Some(|| 2u8) }\n",
            "fn a() -> u8 { let f: fn() -> u8 = || 1u8; f() }\nfn b() -> u8 { let g: fn() -> u8 = || 2u8; g() }\n",
            "fn a() -> u8 { ((|| 1u8) as fn() -> u8)() }\nfn b() -> u8 { ((|| 2u8) as fn() -> u8)() }\n",
            "fn a() -> impl Fn() -> u8 { || 1u8 }\nfn b() -> impl Fn() -> u8 { || 2u8 }\n",
            "fn a() -> Box<dyn Fn() -> u8> { Box::new(|| 1u8) }\nfn b() -> Box<dyn Fn() -> u8> { Box::new(|| 2u8) }\n",
            // literal inside const item / const block / pattern inside closure
            "fn a() -> u8 { const K: u8 = 1u8; K }\nfn b() -> u8 { const K: u8 = 2u8; K }\n",
            "fn a() -> u8 { const { 1u8 } }\nfn b() -> u8 { const { 2u8 } }\n",
            "fn a(x: u8) -> u8 { (|v: u8| match v { 1u8 => 0u8, _ => 1u8 })(x) }\nfn b(y: u8) -> u8 { (|w: u8| match w { 2u8 => 0u8, _ => 1u8 })(y) }\n",
            "fn a() -> String { (|| format!(\"foo\"))() }\nfn b() -> String { (|| format!(\"bar\"))() }\n",
            // reference hole invalidating elided lifetime in return type (references, `'_`, `impl Trait`, and nominal paths)
            "fn a(input: &str) -> &str { if input.is_empty() { \"empty\" } else { input } }\nfn b(raw: &str) -> &str { if raw.is_empty() { \"missing\" } else { raw } }\n",
            "fn a(input: &str) -> Option<&str> { if input.is_empty() { Some(\"empty\") } else { Some(input) } }\nfn b(raw: &str) -> Option<&str> { if raw.is_empty() { Some(\"missing\") } else { Some(raw) } }\n",
            "fn a(input: &str) -> std::borrow::Cow<'_, str> { if input.is_empty() { std::borrow::Cow::Borrowed(\"empty\") } else { std::borrow::Cow::Borrowed(input) } }\nfn b(raw: &str) -> std::borrow::Cow<'_, str> { if raw.is_empty() { std::borrow::Cow::Borrowed(\"missing\") } else { std::borrow::Cow::Borrowed(raw) } }\n",
            "fn a(input: &str) -> std::borrow::Cow<str> { if input.is_empty() { std::borrow::Cow::Borrowed(\"empty\") } else { std::borrow::Cow::Borrowed(input) } }\nfn b(raw: &str) -> std::borrow::Cow<str> { if raw.is_empty() { std::borrow::Cow::Borrowed(\"missing\") } else { std::borrow::Cow::Borrowed(raw) } }\n",
            "fn a(input: &str) -> std::str::Chars { if input.is_empty() { \"empty\".chars() } else { input.chars() } }\nfn b(raw: &str) -> std::str::Chars { if raw.is_empty() { \"missing\".chars() } else { raw.chars() } }\n",
            "fn a(input: &str) -> Slice { if input.is_empty() { Slice(\"empty\") } else { Slice(input) } }\nfn b(raw: &str) -> Slice { if raw.is_empty() { Slice(\"missing\") } else { Slice(raw) } }\n",
            "fn a(input: &str) -> Option<Slice> { if input.is_empty() { Some(Slice(\"empty\")) } else { Some(Slice(input)) } }\nfn b(raw: &str) -> Option<Slice> { if raw.is_empty() { Some(Slice(\"missing\")) } else { Some(Slice(raw)) } }\n",
            "fn a(input: &str) -> impl Iterator<Item = u8> { input.bytes().chain(\"a\".bytes()) }\nfn b(raw: &str) -> impl Iterator<Item = u8> { raw.bytes().chain(\"b\".bytes()) }\n",
            // value only valid under negation
            "fn a() -> i8 { -128i8 }\nfn b() -> i8 { -127i8 }\n",
            // self recursion
            "fn a(n: u8) -> u8 { if n == 0u8 { 1u8 } else { a(n - 1u8) } }\nfn b(n: u8) -> u8 { if n == 0u8 { 2u8 } else { b(n - 1u8) } }\n",
        ];
        for src in cases {
            assert!(unify(src, 8).is_err(), "{src}");
        }
        // Too many distinct holes.
        let src = "fn a() -> u8 { 1u8 + 2u8 + 3u8 }\nfn b() -> u8 { 4u8 + 5u8 + 6u8 }\n";
        assert!(unify(src, 2).is_err());
        assert!(unify(src, 3).is_ok());
    }

    #[test]
    fn copy_static_literals_inside_closures_and_match_arms_parameterize() {
        let ext_src = "pub fn has_unpkg_extension(path: &std::path::Path) -> bool {\n    path.extension().and_then(|s| s.to_str()).is_some_and(|ext| ext.eq_ignore_ascii_case(\"unpkg\"))\n}\npub fn has_npkg_extension(path: &std::path::Path) -> bool {\n    path.extension().and_then(|s| s.to_str()).is_some_and(|ext| ext.eq_ignore_ascii_case(\"npkg\"))\n}\n";
        let au = unify(ext_src, 4).unwrap();
        assert_eq!(au.holes.len(), 1);
        assert_eq!(au.holes[0].ty, "&'static str");
        assert_eq!(au.left_args(), vec!["\"unpkg\""]);
        assert_eq!(au.right_args(), vec!["\"npkg\""]);
        let (l, _) = fns(ext_src);
        let helper = render_helper(ext_src, &l, "has_unpkg_extension_shared", &au, "").unwrap();
        assert!(
            helper.contains("param_0: &'static str")
                && helper.contains("ext.eq_ignore_ascii_case(param_0)"),
            "{helper}"
        );

        let move_closure_src = "fn a(x: u64) -> u64 { (move |v: u64| v + 10u64)(x) }\nfn b(y: u64) -> u64 { (move |w: u64| w + 20u64)(y) }\n";
        let au = unify(move_closure_src, 4).unwrap();
        assert_eq!(au.holes.len(), 1);
        assert_eq!(au.holes[0].ty, "u64");

        let returning_move_src = "fn a() -> impl Fn(u64) -> u64 { move |x| x + 10u64 }\nfn b() -> impl Fn(u64) -> u64 { move |y| y + 20u64 }\n";
        let au = unify(returning_move_src, 4).unwrap();
        assert_eq!(au.holes.len(), 1);
        assert_eq!(au.holes[0].ty, "u64");

        let match_rhs_src = "fn a(x: u8) -> &'static str { match x { 0 => \"zero_a\", _ => \"other\" } }\nfn b(y: u8) -> &'static str { match y { 0 => \"zero_b\", _ => \"other\" } }\n";
        let au = unify(match_rhs_src, 4).unwrap();
        assert_eq!(au.holes.len(), 1);
        assert_eq!(au.holes[0].ty, "&'static str");
    }

    #[test]
    fn parameter_names_avoid_existing_identifiers() {
        let src = "fn a(param_0: u8) -> u8 { param_0 + 1u8 }\nfn b(x: u8) -> u8 { x + 2u8 }\n";
        let au = unify(src, 4).unwrap();
        assert_eq!(au.holes[0].name, "param__0");
    }

    #[test]
    fn explicit_return_lifetime_and_non_ref_holes_still_parameterize() {
        let explicit = "fn a<'a>(input: &'a str) -> &'a str { if input.is_empty() { \"empty\" } else { input } }\nfn b<'a>(raw: &'a str) -> &'a str { if raw.is_empty() { \"missing\" } else { raw } }\n";
        assert!(unify(explicit, 4).is_ok());

        let explicit_nominal = "fn a<'a>(input: &'a str) -> std::str::Chars<'a> { if input.is_empty() { \"empty\".chars() } else { input.chars() } }\nfn b<'a>(raw: &'a str) -> std::str::Chars<'a> { if raw.is_empty() { \"missing\".chars() } else { raw.chars() } }\n";
        assert!(unify(explicit_nominal, 4).is_ok());

        let lifetime_free_inputs = "fn a(x: u64, ys: Vec<usize>) -> CustomReport { CustomReport::new(x, ys.len(), \"alpha\") }\nfn b(y: u64, zs: Vec<usize>) -> CustomReport { CustomReport::new(y, zs.len(), \"beta\") }\n";
        assert!(unify(lifetime_free_inputs, 4).is_ok());

        let non_ref_hole = "fn a(input: &str) -> &str { if input.len() > 1usize { input } else { input } }\nfn b(raw: &str) -> &str { if raw.len() > 2usize { raw } else { raw } }\n";
        assert!(unify(non_ref_hole, 4).is_ok());
    }

    #[test]
    fn render_helper_strips_extern_abi_and_preserves_other_qualifiers() {
        let src = "pub extern \"C\" fn ext_a(x: usize) -> usize { x.wrapping_add(\"alpha\".len()) }\npub extern \"C\" fn ext_b(y: usize) -> usize { y.wrapping_add(\"beta\".len()) }\n";
        let (l, r) = fns(src);
        let au = anti_unify(src, &l, &r, 4).unwrap();
        let helper = render_helper(src, &l, "ext_a_shared", &au, "").unwrap();
        assert!(
            helper.starts_with("fn ext_a_shared(x: usize, param_0: &'static str) -> usize"),
            "{helper}"
        );
        assert!(!helper.contains("extern"), "{helper}");
        assert!(syn::parse_str::<syn::ItemFn>(&helper).is_ok(), "{helper}");

        let unsafe_src = "pub unsafe extern \"C\" fn ext_a(x: usize) -> usize { x.wrapping_add(\"alpha\".len()) }\npub unsafe extern \"C\" fn ext_b(y: usize) -> usize { y.wrapping_add(\"beta\".len()) }\n";
        let (ul, ur) = fns(unsafe_src);
        let uau = anti_unify(unsafe_src, &ul, &ur, 4).unwrap();
        let uhelper = render_helper(unsafe_src, &ul, "ext_a_shared", &uau, "").unwrap();
        assert!(
            uhelper.starts_with("unsafe fn ext_a_shared(x: usize, param_0: &'static str) -> usize"),
            "{uhelper}"
        );
        assert!(!uhelper.contains("extern"), "{uhelper}");
        assert!(syn::parse_str::<syn::ItemFn>(&uhelper).is_ok(), "{uhelper}");
    }

    /// Map every literal token of `func`'s body whose text is a key of `types` to its type.
    fn inferred(func: &syn::ItemFn, types: &[(&str, &str)]) -> BTreeMap<LiteralSpanKey, String> {
        let mut lits = Vec::new();
        literal_tokens(func.block.to_token_stream(), &mut lits);
        lits.iter()
            .filter_map(|lit| {
                let text = lit.to_string();
                types
                    .iter()
                    .find(|(t, _)| *t == text)
                    .map(|(_, ty)| (literal_span_key(lit), (*ty).to_owned()))
            })
            .collect()
    }

    fn unify_inferred(
        src: &str,
        left: &[(&str, &str)],
        right: &[(&str, &str)],
    ) -> Result<AntiUnification, String> {
        let (l, r) = fns(src);
        anti_unify_with_inferred(src, &l, &r, 4, &inferred(&l, left), &inferred(&r, right))
    }

    #[test]
    fn inferred_types_parameterize_unsuffixed_literals() {
        let src =
            "fn a(x: usize) -> usize { x * 2 + 10 }\nfn b(y: usize) -> usize { y * 3 + 10 }\n";
        assert!(unify(src, 4).is_err(), "unsuffixed literals need inference");

        let all = [("2", "usize"), ("3", "usize"), ("10", "usize")];
        let au = unify_inferred(src, &all, &all).unwrap();
        assert_eq!(au.holes.len(), 1);
        assert_eq!(au.holes[0].ty, "usize");
        assert_eq!(
            (au.left_args(), au.right_args()),
            (vec!["2".to_owned()], vec!["3".to_owned()])
        );
        let (l, _) = fns(src);
        let helper = render_helper(src, &l, "a_shared", &au, "").unwrap();
        assert_eq!(
            helper,
            "fn a_shared(x: usize, param_0: usize) -> usize { x * param_0 + 10 }"
        );

        let floats = "fn a(x: f64) -> f64 { x * 1.5 }\nfn b(y: f64) -> f64 { y * 2.5 }\n";
        let au = unify_inferred(floats, &[("1.5", "f64")], &[("2.5", "f64")]).unwrap();
        assert_eq!(au.holes[0].ty, "f64");

        // A suffixed literal pairs with an unsuffixed one inferred to the same type.
        let mixed = "fn a(x: u8) -> u8 { x + 1u8 }\nfn b(y: u8) -> u8 { y + 2 }\n";
        let au = unify_inferred(mixed, &[], &[("2", "u8")]).unwrap();
        assert_eq!(au.holes[0].ty, "u8");
    }

    #[test]
    fn inferred_holes_are_keyed_by_type() {
        let src = "fn a(x: u8, y: u16) -> u16 { (x + 1) as u16 + y + 1 }\nfn b(p: u8, q: u16) -> u16 { (p + 2) as u16 + q + 2 }\n";
        let (l, r) = fns(src);
        let mut left = BTreeMap::new();
        let mut right = BTreeMap::new();
        for (func, map, text) in [(&l, &mut left, "1"), (&r, &mut right, "2")] {
            let mut lits = Vec::new();
            literal_tokens(func.block.to_token_stream(), &mut lits);
            let found: Vec<_> = lits.iter().filter(|lit| lit.to_string() == text).collect();
            assert_eq!(found.len(), 2);
            map.insert(literal_span_key(found[0]), "u8".to_owned());
            map.insert(literal_span_key(found[1]), "u16".to_owned());
        }
        let au = anti_unify_with_inferred(src, &l, &r, 4, &left, &right).unwrap();
        let tys: Vec<&str> = au.holes.iter().map(|h| h.ty.as_str()).collect();
        assert_eq!(tys, vec!["u8", "u16"]);
    }

    #[test]
    fn inconsistent_inferred_types_are_rejected() {
        let src = "fn a(x: usize) -> usize { x + 2 }\nfn b(y: usize) -> usize { y + 3 }\n";
        let err = unify_inferred(src, &[("2", "usize")], &[("3", "u8")]).unwrap_err();
        assert!(err.contains("different types"), "{err}");
        assert!(unify_inferred(src, &[("2", "usize")], &[]).is_err());
        assert!(unify_inferred(src, &[("2", "f64")], &[("3", "f64")]).is_err());

        let wide =
            "fn a(x: u8) -> u8 { x.wrapping_add(300) }\nfn b(y: u8) -> u8 { y.wrapping_add(7) }\n";
        let err = unify_inferred(wide, &[("300", "u8")], &[("7", "u8")]).unwrap_err();
        assert!(err.contains("does not fit"), "{err}");

        let contradicts = "fn a(x: u8) -> u8 { x + 1u8 }\nfn b(y: u8) -> u8 { y + 2u8 }\n";
        let err = unify_inferred(contradicts, &[("1u8", "usize")], &[]).unwrap_err();
        assert!(err.contains("suffix"), "{err}");
    }

    fn lift(src: &str, max: usize) -> Result<ClosureUnification, String> {
        let file = syn::parse_file(src).unwrap();
        let (l, r) = fns(src);
        anti_unify_with_closures(src, &file, &l, &r, max)
    }

    #[test]
    fn wrapping_method_swap_lifts_into_generic_closure_helper() {
        let src = "pub fn add_all(x: u64, y: u64) -> u64 {\n    let z: u64 = x.wrapping_mul(3u64);\n    z.wrapping_add(y)\n}\n\npub fn sub_all(a: u64, b: u64) -> u64 {\n    let c: u64 = a.wrapping_mul(3u64);\n    c.wrapping_sub(b)\n}\n";
        let cu = lift(src, 2).unwrap();
        assert_eq!(cu.helper_name, "add_all_shared");
        assert_eq!(
            cu.helper,
            "fn add_all_shared<F: Fn(u64, u64) -> u64>(x: u64, y: u64, op_0: F) -> u64 {\n    let z: u64 = x.wrapping_mul(3u64);\n    op_0(z, y)\n}"
        );
        assert_eq!(
            cu.left_call,
            "self::add_all_shared(x, y, |a, b| a.wrapping_add(b))"
        );
        assert_eq!(
            cu.right_call,
            "self::add_all_shared(a, b, |a, b| a.wrapping_sub(b))"
        );
        assert_eq!(cu.ops.len(), 1);
        assert_eq!(cu.ops[0].bound, "Fn(u64, u64) -> u64");
        assert!(
            cu.rewritten.starts_with(
                "fn add_all_shared<F: Fn(u64, u64) -> u64>(x: u64, y: u64, op_0: F) -> u64 {"
            ),
            "{}",
            cu.rewritten
        );
        assert!(
            cu.rewritten.contains(
                "pub fn add_all(x: u64, y: u64) -> u64 {\n    self::add_all_shared(x, y, |a, b| a.wrapping_add(b))\n}"
            ),
            "{}",
            cu.rewritten
        );
        assert!(
            cu.rewritten.contains(
                "pub fn sub_all(a: u64, b: u64) -> u64 {\n    self::add_all_shared(a, b, |a, b| a.wrapping_sub(b))\n}"
            ),
            "{}",
            cu.rewritten
        );

        let usize_src = "fn up(n: usize, k: usize) -> usize { n.wrapping_add(k).max(1) }\nfn down(m: usize, j: usize) -> usize { m.wrapping_sub(j).max(1) }\n";
        let cu = lift(usize_src, 1).unwrap();
        assert_eq!(cu.ops[0].bound, "Fn(usize, usize) -> usize");
        assert!(cu.helper.contains("op_0(n, k).max(1)"), "{}", cu.helper);
    }

    #[test]
    fn operator_and_predicate_swaps_lift_into_separate_closures() {
        let src = "fn is_a(c: char, k: u32) -> bool { c.is_ascii_digit() && k > 3 }\nfn is_b(d: char, m: u32) -> bool { d.is_ascii_alphabetic() && m < 3 }\n";
        let cu = lift(src, 2).unwrap();
        assert!(
            cu.helper.starts_with(
                "fn is_a_shared<F0: Fn(char) -> bool, F1: Fn(u32, u32) -> bool>(c: char, k: u32, op_0: F0, op_1: F1) -> bool { op_0(c) && op_1(k, 3) }"
            ),
            "{}",
            cu.helper
        );
        assert_eq!(
            cu.right_call,
            "self::is_a_shared(d, m, |a| a.is_ascii_alphabetic(), |a, b| a < b)"
        );
        assert!(lift(src, 1).unwrap_err().contains("exceed"));

        // One swap used twice becomes one closure parameter.
        let twice = "fn a(x: u64, y: u64) -> (u64, u64) { (x + y, y + x) }\nfn b(p: u64, q: u64) -> (u64, u64) { (p * q, q * p) }\n";
        let cu = lift(twice, 1).unwrap();
        assert!(
            cu.helper.contains("(op_0(x, y), op_0(y, x))"),
            "{}",
            cu.helper
        );
        assert_eq!(cu.left_call, "self::a_shared(x, y, |a, b| a + b)");
        assert_eq!(cu.right_call, "self::a_shared(p, q, |a, b| a * b)");

        // Shift amounts keep their own (default `i32`) type.
        let shifts = "fn a(x: u64) -> u64 { x << 2 }\nfn b(y: u64) -> u64 { y >> 2 }\n";
        assert_eq!(lift(shifts, 1).unwrap().ops[0].bound, "Fn(u64, i32) -> u64");
    }

    #[test]
    fn unsafe_closure_lifts_are_rejected() {
        let cases = [
            // operand types unknown
            (
                "fn a(v: &[u64]) -> u64 { v[0] + v[1] }\nfn b(w: &[u64]) -> u64 { w[0] * w[1] }\n",
                "no provable",
            ),
            // differing operation inside a closure
            (
                "fn a(x: u64) -> u64 { (|q: u64| q + x)(1u64) }\nfn b(y: u64) -> u64 { (|q: u64| q * y)(1u64) }\n",
                "inside a closure",
            ),
            // literals also differ
            (
                "fn a(x: u64) -> u64 { x.wrapping_add(1u64) + 2u64 }\nfn b(x: u64) -> u64 { x.wrapping_sub(1u64) + 3u64 }\n",
                "literals also differ",
            ),
            // other structural differences
            (
                "fn a(x: u64) -> u64 { x.wrapping_add(1u64).count_ones() as u64 }\nfn b(x: u64) -> u64 { x.wrapping_sub(1u64).count_zeros() as u64 }\n",
                "differ",
            ),
            // `?` inside an operand
            (
                "fn a(x: Option<u64>, y: u64) -> Option<u64> { Some((x? as u64) + y) }\nfn b(x: Option<u64>, y: u64) -> Option<u64> { Some((x? as u64) * y) }\n",
                "`?`",
            ),
            // different signatures (arithmetic vs comparison)
            (
                "fn a(x: u64, y: u64) -> bool { (x + y) == 0u64 }\nfn b(x: u64, y: u64) -> bool { (x < y) == false }\n",
                "different signatures",
            ),
            // nested sites
            (
                "fn a(x: u64, y: u64) -> u64 { x.wrapping_add(y).wrapping_mul(y) }\nfn b(x: u64, y: u64) -> u64 { x.wrapping_sub(y).wrapping_div(y) }\n",
                "nested",
            ),
            // short-circuit operators are never lifted
            (
                "fn a(x: bool, y: bool) -> bool { x && y }\nfn b(x: bool, y: bool) -> bool { x || y }\n",
                "no differing",
            ),
            // type generics, const fns, self recursion
            (
                "fn a<T: Copy>(x: u64, _t: T) -> u64 { x + 1u64 }\nfn b<T: Copy>(x: u64, _t: T) -> u64 { x * 1u64 }\n",
                "generics",
            ),
            (
                "const fn a(x: u64) -> u64 { x + 1u64 }\nconst fn b(x: u64) -> u64 { x * 1u64 }\n",
                "const fn",
            ),
            (
                "fn a(x: u64) -> u64 { if x == 0u64 { 0u64 } else { a(x - 1u64) + x } }\nfn b(x: u64) -> u64 { if x == 0u64 { 0u64 } else { b(x - 1u64) * x } }\n",
                "refers to itself",
            ),
        ];
        for (src, why) in cases {
            let err = lift(src, 4).unwrap_err();
            assert!(err.contains(why), "expected `{why}` in: {err}\n{src}");
        }
    }

    #[test]
    fn helper_name_skips_used_identifiers() {
        let canon = syn::Ident::new("f", proc_macro2::Span::call_site());
        let used: BTreeSet<String> = ["f_shared".to_owned()].into();
        let planned: BTreeSet<String> = ["f_shared_1".to_owned()].into();
        assert_eq!(helper_name(&canon, &used, &planned), "f_shared_2");
    }

    #[test]
    fn degenerate_identity_literal_passthroughs_are_rejected() {
        let cases = [
            "fn a() -> &'static str { \"x\" }\nfn b() -> &'static str { \"y\" }\n",
            "fn a() -> &'static str { return \"x\"; }\nfn b() -> &'static str { return \"y\"; }\n",
            "fn a() -> u64 { 1u64 }\nfn b() -> u64 { 2u64 }\n",
            "fn a() -> bool { true }\nfn b() -> bool { false }\n",
            "fn a() -> i32 { -1i32 }\nfn b() -> i32 { -2i32 }\n",
            "fn a() -> &'static str { let s = \"x\"; s }\nfn b() -> &'static str { let t = \"y\"; t }\n",
            "fn a() -> (&'static str, u8) { (\"x\", 1u8) }\nfn b() -> (&'static str, u8) { (\"y\", 2u8) }\n",
        ];
        for src in cases {
            let err = unify(src, 4).unwrap_err();
            assert!(
                err.contains("trivial pass-through"),
                "expected trivial pass-through rejection for `{src}`, got: {err}"
            );
        }
    }
}
