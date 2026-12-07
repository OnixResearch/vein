//! Syntactic anti-unification of literal-only divergent same-file function pairs.
//!
//! Two functions that are strictly alpha-equivalent except for literal tokens are merged
//! into one private helper whose differing literals become parameters. A literal becomes
//! a parameter (a *hole*) only when the replacement is provably type- and
//! behavior-preserving:
//!
//! - it sits in a plain runtime expression position (never in a pattern, type, array
//!   length, generic argument, `const` block, nested item, attribute, or macro input);
//! - both sides have the same literal kind and an exactly known type (`&'static str`,
//!   `&'static [u8; N]`, `u8`, `char`, `bool`, or matching explicit numeric suffixes);
//! - it is not captured by a closure or non-`move` `async` block, and it is not borrowed
//!   (which could rely on `'static` rvalue promotion);
//! - adding a reference-typed hole does not invalidate elided lifetimes in the return type.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{LineColumn, Literal, TokenStream, TokenTree};
use quote::ToTokens;
use syn::ext::IdentExt;
use syn::visit::Visit;

use super::edits::{block_byte_span, first_sig_token_span, line_col_to_byte_offset};
use super::equivalence::attr_name;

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
}

type SpanKey = (usize, usize);

fn key(lc: LineColumn) -> SpanKey {
    (lc.line, lc.column)
}

/// Positions of `ExprLit`s that may be replaced by a runtime parameter, mapped to whether
/// the literal is (transitively) borrowed by a `&`/`&mut` expression.
#[derive(Default)]
struct HoleSites {
    forbidden: usize,
    borrowed: usize,
    sites: BTreeMap<SpanKey, bool>,
}

impl HoleSites {
    fn of(block: &syn::Block) -> BTreeMap<SpanKey, bool> {
        let mut scan = Self::default();
        scan.visit_block(block);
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
            self.sites
                .insert(key(node.lit.span().start()), self.borrowed > 0);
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

    fn visit_local(&mut self, node: &'ast syn::Local) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_pat(&node.pat);
        if let Some(init) = &node.init {
            if pat_has_by_ref(&node.pat) {
                self.borrow(|s| s.visit_expr(&init.expr));
            } else {
                self.visit_expr(&init.expr);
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
        self.forbid(|s| syn::visit::visit_expr_closure(s, node));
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

/// Exact Rust type shared by two differing literals, or why none can be proven.
fn hole_type(left: &Literal, right: &Literal) -> Result<String, String> {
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
            let suffix = a.suffix();
            if suffix.is_empty() || suffix != b.suffix() {
                return Err(format!(
                    "integer literals `{left}` vs `{right}` need the same explicit type suffix (unsuffixed integers take their type from context)"
                ));
            }
            int_fits(&a, suffix)?;
            int_fits(&b, suffix)?;
            Ok(suffix.to_owned())
        }
        (Lit::Float(a), Lit::Float(b)) => {
            let suffix = a.suffix();
            if !matches!(suffix, "f32" | "f64") || suffix != b.suffix() {
                return Err(format!(
                    "float literals `{left}` vs `{right}` need the same explicit `f32`/`f64` suffix (unsuffixed floats take their type from context)"
                ));
            }
            Ok(suffix.to_owned())
        }
        _ => Err(mismatch()),
    }
}

fn is_reference_type(ty: &str) -> bool {
    ty.starts_with('&')
}

/// Primitive scalar/slice type names that carry no lifetime parameters.
const PRIMITIVE_TYPES: &[&str] = &[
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

/// Anti-unify the bodies of `left` (canonical, sliced from `left_src`) and `right`, which
/// must already be strictly alpha-equivalent modulo literal tokens.
pub(super) fn anti_unify(
    left_src: &str,
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    max_params: usize,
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

    let (mut left_lits, mut right_lits) = (Vec::new(), Vec::new());
    literal_tokens(left.block.to_token_stream(), &mut left_lits);
    literal_tokens(right.block.to_token_stream(), &mut right_lits);
    if left_lits.len() != right_lits.len() {
        return Err("literal token sequences are misaligned".to_owned());
    }
    let left_sites = HoleSites::of(&left.block);
    let right_sites = HoleSites::of(&right.block);

    let mut holes: Vec<Hole> = Vec::new();
    let mut by_pair: BTreeMap<(String, String), usize> = BTreeMap::new();
    let mut sites = Vec::new();
    for (l, r) in left_lits.iter().zip(&right_lits) {
        let (lt, rt) = (l.to_string(), r.to_string());
        if lt == rt {
            continue;
        }
        let position_err = || {
            format!(
                "differing literal `{lt}` vs `{rt}` is not in a plain expression position (pattern, macro input, type, array length, const context, nested item, closure, or non-`move` async block)"
            )
        };
        let l_borrowed = *left_sites
            .get(&key(l.span().start()))
            .ok_or_else(position_err)?;
        let r_borrowed = *right_sites
            .get(&key(r.span().start()))
            .ok_or_else(position_err)?;
        let ty = hole_type(l, r)?;
        if l_borrowed || r_borrowed {
            return Err(format!(
                "borrowed literal `{lt}` vs `{rt}` may rely on `'static` promotion"
            ));
        }
        let idx = match by_pair.get(&(lt.clone(), rt.clone())) {
            Some(&idx) => idx,
            None => {
                let idx = holes.len();
                by_pair.insert((lt.clone(), rt.clone()), idx);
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
    if holes.iter().any(|h| is_reference_type(&h.ty))
        && (!sig_safe_for_ref_hole(&left.sig) || !sig_safe_for_ref_hole(&right.sig))
    {
        return Err(
            "adding a reference parameter would break elided lifetimes in the return type"
                .to_owned(),
        );
    }

    let mut taken = BTreeSet::new();
    idents_in(left.to_token_stream(), &mut taken);
    idents_in(right.to_token_stream(), &mut taken);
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
    let sig_start = byte(src, first_sig_token_span(&func.sig).start(), "signature")?;
    let (_, block_end) = block_byte_span(src, &func.block)?;

    let extra = au
        .holes
        .iter()
        .map(|h| format!("{}: {}", h.name, h.ty))
        .collect::<Vec<_>>()
        .join(", ");
    let params = if func.sig.inputs.is_empty() {
        extra
    } else if func.sig.inputs.trailing_punct() {
        format!(" {extra}")
    } else {
        format!(", {extra}")
    };
    let ident = &func.sig.ident;
    let close = func.sig.paren_token.span.close().start();
    let mut edits: Vec<(usize, usize, String)> = vec![
        (
            byte(src, ident.span().start(), "name")?,
            byte(src, ident.span().end(), "name")?,
            name.to_owned(),
        ),
        (
            byte(src, close, "parameter list")?,
            byte(src, close, "parameter list")?,
            params,
        ),
    ];
    if let Some(abi) = &func.sig.abi {
        // The helper is private and Rust-only; drop `extern "..."` so reference holes
        // never violate FFI ABI lints (`improper_ctypes_definitions`).
        edits.push((
            byte(src, abi.extern_token.span.start(), "abi")?,
            byte(src, func.sig.fn_token.span.start(), "fn keyword")?,
            String::new(),
        ));
    }
    for &(start, end, idx) in &au.left_sites {
        let hole = au
            .holes
            .get(idx)
            .ok_or_else(|| "hole index out of range".to_owned())?;
        edits.push((start, end, hole.name.clone()));
    }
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
            attrs.push_str(indent);
        }
    }
    Ok(format!("{attrs}{text}"))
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
            // closure capture (non-`move` and `move` closures that may coerce to `fn(...)`)
            "fn a() -> u8 { (|| 1u8)() }\nfn b() -> u8 { (|| 2u8)() }\n",
            "fn a() -> fn() -> u8 { move || 1u8 }\nfn b() -> fn() -> u8 { move || 2u8 }\n",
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

    #[test]
    fn helper_name_skips_used_identifiers() {
        let canon = syn::Ident::new("f", proc_macro2::Span::call_site());
        let used: BTreeSet<String> = ["f_shared".to_owned()].into();
        let planned: BTreeSet<String> = ["f_shared_1".to_owned()].into();
        assert_eq!(helper_name(&canon, &used, &planned), "f_shared_2");
    }
}
