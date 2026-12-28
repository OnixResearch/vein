//! Cross-struct method extraction.
//!
//! Two inherent methods on two *different* named structs of one module are extractable
//! when they are strictly alpha-equivalent and touch `self` only through named field
//! projections (`self.<field>`) of fields both structs declare with identical types:
//!
//! - [`plan_cross_struct_field_helper`] (Strategy A) moves the canonical body into a
//!   private free helper taking one `&`/`&mut` parameter per accessed field and rewrites
//!   both methods to delegate to it.
//! - [`plan_cross_struct_trait_extract`] (Strategy B) moves two or more shared methods into
//!   default methods of a private trait with per-field accessors, implements the trait for
//!   both structs, and rewrites every method to a UFCS `<Self as Trait>::m(self, ..)` call.
//!
//! Every field projection is rewritten through a reference binding with the exact place
//! semantics of the original (`self.f` -> `*f`, `self.f.x` -> `f.x`, `self.f[i]` ->
//! `f[i]`, `&self.f` -> `f`). Every rewritten file is re-parsed; anything that cannot be
//! proven safe is an `Err` describing why.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{LineColumn, TokenStream, TokenTree};
use quote::ToTokens;
use syn::ext::IdentExt;
use syn::spanned::Spanned;
use syn::visit::Visit;

use super::anti_unify::helper_name;
use super::edits::{
    apply_file_edits, block_byte_span, first_sig_token_span, line_col_to_byte_offset,
    line_indent_at_offset,
};
use super::equivalence::{
    COPYABLE_FN_ATTRS, EquivalenceCheck, attr_name, check_strict_alpha_equivalence,
    is_thin_delegation_block,
};
use super::methods::{
    block_body_token_count, is_trivial_field_getter_block, method_view, module_items,
};
use super::planner::build_delegation_call;
use super::resolve::{FileImportEnv, PatternEnv, file_idents};
use super::{FileEdit, FileEditKind};

/// Most fields a shared method may touch before the extraction stops paying for itself.
const MAX_SHARED_FIELDS: usize = 4;

/// Minimum body leaf tokens (excluding the method signature) required before extracting a
/// standalone cross-struct free field helper, preventing trivial 1-expression getters from
/// producing wrapper bloat or recursive wrapper towers.
const MIN_FIELD_HELPER_BODY_TOKENS: usize = 6;

const PRIMITIVES: &[&str] = &[
    "bool", "char", "f32", "f64", "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32",
    "u64", "u128", "usize",
];

/// Prefixes of primitive method families that take `self` by value (or `&self`) and
/// never mutate the receiver.
const PRIMITIVE_READ_ONLY_PREFIXES: &[&str] = &[
    "checked_",
    "ilog",
    "is_ascii",
    "overflowing_",
    "saturating_",
    "wrapping_",
];

/// Primitive (and by-value std operator) methods known not to mutate the receiver. Any
/// other method under `&mut self` (`add_assign`, `clone_from`, `make_ascii_*`, ...) is
/// treated as potentially mutating.
const PRIMITIVE_READ_ONLY_METHODS: &[&str] = &[
    "abs",
    "abs_diff",
    "acos",
    "acosh",
    "add",
    "asin",
    "asinh",
    "atan",
    "atan2",
    "atanh",
    "bitand",
    "bitor",
    "bitxor",
    "cbrt",
    "ceil",
    "clamp",
    "classify",
    "clone",
    "cmp",
    "copied",
    "copysign",
    "cos",
    "cosh",
    "count_ones",
    "count_zeros",
    "div",
    "div_ceil",
    "div_euclid",
    "eq",
    "eq_ignore_ascii_case",
    "exp",
    "exp2",
    "exp_m1",
    "floor",
    "fract",
    "ge",
    "gt",
    "hypot",
    "is_alphabetic",
    "is_alphanumeric",
    "is_control",
    "is_digit",
    "is_finite",
    "is_infinite",
    "is_lowercase",
    "is_nan",
    "is_negative",
    "is_normal",
    "is_numeric",
    "is_positive",
    "is_power_of_two",
    "is_sign_negative",
    "is_sign_positive",
    "is_subnormal",
    "is_uppercase",
    "is_whitespace",
    "isqrt",
    "le",
    "leading_ones",
    "leading_zeros",
    "len_utf16",
    "len_utf8",
    "ln",
    "ln_1p",
    "log",
    "log10",
    "log2",
    "lt",
    "max",
    "midpoint",
    "min",
    "mul",
    "mul_add",
    "ne",
    "neg",
    "next_multiple_of",
    "next_power_of_two",
    "not",
    "partial_cmp",
    "pow",
    "powf",
    "powi",
    "recip",
    "rem",
    "rem_euclid",
    "reverse_bits",
    "rotate_left",
    "rotate_right",
    "round",
    "round_ties_even",
    "shl",
    "shr",
    "signum",
    "sin",
    "sin_cos",
    "sinh",
    "sqrt",
    "sub",
    "swap_bytes",
    "tan",
    "tanh",
    "then",
    "then_some",
    "to_ascii_lowercase",
    "to_ascii_uppercase",
    "to_be",
    "to_be_bytes",
    "to_bits",
    "to_degrees",
    "to_digit",
    "to_le",
    "to_le_bytes",
    "to_lowercase",
    "to_ne_bytes",
    "to_owned",
    "to_radians",
    "to_string",
    "to_uppercase",
    "total_cmp",
    "trailing_ones",
    "trailing_zeros",
    "trunc",
    "unsigned_abs",
];

/// Owned std containers whose listed methods are known `&self` methods.
const CONTAINERS: &[&str] = &[
    "BTreeMap", "BTreeSet", "HashMap", "HashSet", "Option", "String", "Vec", "VecDeque",
];

/// Owned std types that never hide a lifetime parameter.
const OWNED_STD: &[&str] = &["Arc", "Box", "PathBuf", "Rc", "Result"];

/// Methods that only read an owned std container.
const READ_ONLY_METHODS: &[&str] = &[
    "as_bytes",
    "as_deref",
    "as_ref",
    "as_slice",
    "as_str",
    "bytes",
    "char_indices",
    "chars",
    "chunks",
    "clone",
    "concat",
    "contains",
    "contains_key",
    "ends_with",
    "find",
    "first",
    "get",
    "is_empty",
    "is_none",
    "is_some",
    "iter",
    "join",
    "keys",
    "last",
    "len",
    "lines",
    "parse",
    "split",
    "starts_with",
    "to_lowercase",
    "to_owned",
    "to_string",
    "to_uppercase",
    "to_vec",
    "trim",
    "values",
    "windows",
];

/// `Vec<T>` methods that resolve identically on `[T]`.
const SLICE_METHODS: &[&str] = &[
    "chunks",
    "concat",
    "contains",
    "ends_with",
    "first",
    "get",
    "is_empty",
    "iter",
    "join",
    "last",
    "len",
    "starts_with",
    "to_owned",
    "to_vec",
    "windows",
];

/// `String` methods that resolve identically on `str`.
const STR_METHODS: &[&str] = &[
    "as_bytes",
    "bytes",
    "char_indices",
    "chars",
    "contains",
    "ends_with",
    "find",
    "get",
    "is_empty",
    "len",
    "lines",
    "parse",
    "split",
    "starts_with",
    "to_lowercase",
    "to_owned",
    "to_string",
    "to_uppercase",
    "trim",
];

/// By-value trait methods that std also implements for `&T`, so `f.m()` on a reference
/// binding could resolve differently from `(*f).m()`.
const REF_SHADOWED_METHODS: &[&str] = &[
    "clamp",
    "cmp",
    "into",
    "into_iter",
    "max",
    "min",
    "partial_cmp",
    "try_into",
];

/// Where the two structs, their inherent `impl` blocks, and the generated item live.
#[derive(Debug, Clone, Copy)]
pub struct CrossStructTarget<'a> {
    pub repo: &'a str,
    pub path: &'a str,
    pub src: &'a str,
    /// Inline module path from the file root holding both structs and both `impl`s
    /// (empty for the file root).
    pub module: &'a [String],
    /// Canonical struct: the generated item is inserted after its `impl` block.
    pub struct_a: &'a str,
    pub struct_b: &'a str,
}

/// A validated cross-struct extraction: byte edits for one file and the rewritten file.
#[derive(Debug, Clone)]
pub struct CrossStructPlan {
    /// Name of the generated free helper (Strategy A) or trait (Strategy B).
    pub generated: String,
    pub edits: Vec<FileEdit>,
    /// The file after applying `edits` (proven to parse).
    pub rewritten: String,
    pub summary: String,
}

/// How a method borrows `self`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SelfReceiver {
    /// `&self`
    Shared,
    /// `&mut self`
    Unique,
}

/// Syntactic position of one `self.<field>` projection, deciding how it is re-rendered
/// through a reference binding `f`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum SiteContext {
    /// Any place or value position: rendered `*f`.
    Plain,
    /// Base of a field access or index (`self.f.x`, `self.f[i]`): rendered `f`.
    Projection,
    /// Operand of `?`, `.await`, or a call (`(self.f)()`): rendered `(*f)`.
    Postfix,
    /// Operand of a shared borrow `&self.f` whose `&` starts at the given position.
    SharedRef(LineColumn),
    /// Receiver of the named method call `self.f.m(..)`.
    MethodReceiver(String),
}

/// One `self.<field>` occurrence in a method body.
#[derive(Debug, Clone)]
pub(super) struct FieldSite {
    pub field: String,
    /// Start of the `self` token.
    pub start: LineColumn,
    /// End of the field name.
    pub end: LineColumn,
    pub context: SiteContext,
}

/// A field accessed by a shared method, declared identically by both structs.
#[derive(Clone)]
pub(super) struct SharedField {
    pub ident: syn::Ident,
    pub ty: syn::Type,
    pub mutable: bool,
}

impl SharedField {
    fn name(&self) -> String {
        self.ident.to_string()
    }
}

/// Every use of `self` in one method, proven to be named field projections only.
#[derive(Clone)]
pub(super) struct SelfFieldAccess {
    pub receiver: SelfReceiver,
    /// Accessed fields in the declaration order of the method's own struct.
    pub fields: Vec<SharedField>,
    pub sites: Vec<FieldSite>,
}

// ---------------------------------------------------------------------------
// Field-projection analysis
// ---------------------------------------------------------------------------

fn bare_self(expr: &syn::Expr) -> bool {
    matches!(expr, syn::Expr::Path(p) if p.qself.is_none() && p.path.is_ident("self"))
}

fn self_field(expr: &syn::Expr) -> Option<&syn::ExprField> {
    match expr {
        syn::Expr::Field(f) if bare_self(&f.base) => Some(f),
        _ => None,
    }
}

fn contains_ident(stream: TokenStream, name: &str) -> bool {
    stream.into_iter().any(|tree| match tree {
        TokenTree::Ident(id) => id == name,
        TokenTree::Group(g) => contains_ident(g.stream(), name),
        TokenTree::Punct(_) | TokenTree::Literal(_) => false,
    })
}

fn is_compound_assign(op: &syn::BinOp) -> bool {
    matches!(
        op,
        syn::BinOp::AddAssign(_)
            | syn::BinOp::SubAssign(_)
            | syn::BinOp::MulAssign(_)
            | syn::BinOp::DivAssign(_)
            | syn::BinOp::RemAssign(_)
            | syn::BinOp::BitXorAssign(_)
            | syn::BinOp::BitAndAssign(_)
            | syn::BinOp::BitOrAssign(_)
            | syn::BinOp::ShlAssign(_)
            | syn::BinOp::ShrAssign(_)
    )
}

/// Whether a pattern binds anything by `ref mut` (a mutable borrow of its scrutinee).
fn pat_has_ref_mut(pat: &syn::Pat) -> bool {
    struct Finder(bool);
    impl<'ast> Visit<'ast> for Finder {
        fn visit_pat_ident(&mut self, p: &'ast syn::PatIdent) {
            self.0 |= p.by_ref.is_some() && p.mutability.is_some();
            syn::visit::visit_pat_ident(self, p);
        }
    }
    let mut finder = Finder(false);
    finder.visit_pat(pat);
    finder.0
}

struct RawSite {
    field: syn::Ident,
    start: LineColumn,
    end: LineColumn,
    context: SiteContext,
    in_mut_place: bool,
}

/// Collects every `self.<field>` projection and rejects any other use of `self`.
struct SelfScan {
    sites: Vec<RawSite>,
    violation: Option<String>,
    /// Depth of enclosing positions that may mutably borrow their operand.
    mut_depth: usize,
    /// Context of the next visited expression.
    context: SiteContext,
}

impl SelfScan {
    fn fail(&mut self, why: String) {
        self.violation.get_or_insert(why);
    }

    fn visit_in(&mut self, context: SiteContext, mutable: bool, expr: &syn::Expr) {
        self.context = context;
        self.mut_depth += usize::from(mutable);
        self.visit_expr(expr);
        self.mut_depth -= usize::from(mutable);
    }

    fn record(&mut self, f: &syn::ExprField, context: SiteContext) {
        let syn::Member::Named(name) = &f.member else {
            return self
                .fail("`self.<index>` projections of tuple fields are not extractable".to_owned());
        };
        self.sites.push(RawSite {
            field: name.clone(),
            start: f.base.span().start(),
            end: name.span().end(),
            context,
            in_mut_place: self.mut_depth > 0,
        });
    }
}

impl<'ast> Visit<'ast> for SelfScan {
    fn visit_expr(&mut self, expr: &'ast syn::Expr) {
        if self.violation.is_some() {
            return;
        }
        let context = std::mem::replace(&mut self.context, SiteContext::Plain);
        if let Some(f) = self_field(expr) {
            return self.record(f, context);
        }
        match expr {
            syn::Expr::Path(_) if bare_self(expr) => self.fail(
                "`self` is used as a whole value (only `self.<field>` projections are extractable)"
                    .to_owned(),
            ),
            syn::Expr::MethodCall(m) if bare_self(&m.receiver) => self.fail(format!(
                "`self.{}()` calls a method on `self`, which a field projection cannot reach",
                m.method
            )),
            syn::Expr::Field(f) => self.visit_in(SiteContext::Projection, false, &f.base),
            syn::Expr::Index(i) => {
                self.visit_in(SiteContext::Projection, false, &i.expr);
                self.visit_in(SiteContext::Plain, false, &i.index);
            }
            syn::Expr::Try(t) => self.visit_in(SiteContext::Postfix, false, &t.expr),
            syn::Expr::Await(a) => self.visit_in(SiteContext::Postfix, false, &a.base),
            syn::Expr::Call(c) => {
                self.visit_in(SiteContext::Postfix, true, &c.func);
                for arg in &c.args {
                    self.visit_in(SiteContext::Plain, false, arg);
                }
            }
            syn::Expr::Assign(a) => {
                self.visit_in(SiteContext::Plain, true, &a.left);
                self.visit_in(SiteContext::Plain, false, &a.right);
            }
            syn::Expr::Binary(b) if is_compound_assign(&b.op) => {
                self.visit_in(SiteContext::Plain, true, &b.left);
                self.visit_in(SiteContext::Plain, false, &b.right);
            }
            syn::Expr::Reference(r) => match self_field(&r.expr) {
                Some(f) if r.mutability.is_none() => {
                    self.record(f, SiteContext::SharedRef(r.and_token.span.start()));
                }
                _ => self.visit_in(SiteContext::Plain, r.mutability.is_some(), &r.expr),
            },
            syn::Expr::MethodCall(m) => {
                // Only a direct `self.f.m(..)` receiver is classified by method name; any
                // deeper receiver chain is conservatively a mutable place.
                let direct = self_field(&m.receiver).is_some();
                self.visit_in(
                    SiteContext::MethodReceiver(m.method.to_string()),
                    !direct,
                    &m.receiver,
                );
                for arg in &m.args {
                    self.visit_in(SiteContext::Plain, false, arg);
                }
            }
            syn::Expr::Match(m) => {
                let ref_mut = m.arms.iter().any(|arm| pat_has_ref_mut(&arm.pat));
                self.visit_in(SiteContext::Plain, ref_mut, &m.expr);
                for arm in &m.arms {
                    self.visit_arm(arm);
                }
            }
            syn::Expr::Let(l) => {
                self.visit_pat(&l.pat);
                self.visit_in(SiteContext::Plain, pat_has_ref_mut(&l.pat), &l.expr);
            }
            _ => syn::visit::visit_expr(self, expr),
        }
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        self.visit_pat(&local.pat);
        if let Some(init) = &local.init {
            self.visit_in(SiteContext::Plain, pat_has_ref_mut(&local.pat), &init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_in(SiteContext::Plain, false, diverge);
            }
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if contains_ident(mac.tokens.clone(), "self") {
            self.fail(format!(
                "`self` is used inside the macro `{}!`, whose expansion cannot be rewritten",
                mac.path.to_token_stream()
            ));
        }
    }
}

fn receiver_kind(method: &syn::ImplItemFn) -> Result<SelfReceiver, String> {
    let Some(receiver) = method.sig.receiver() else {
        return Err("associated function has no `self` receiver".to_owned());
    };
    match &receiver.reference {
        None => Err("receiver takes `self` by value (or as a typed `self: ..`)".to_owned()),
        Some(_) if receiver.colon_token.is_some() => {
            Err("typed `self: ..` receivers are not extractable".to_owned())
        }
        Some((_, Some(_))) => {
            Err("receivers with an explicit lifetime are not extractable".to_owned())
        }
        Some((_, None)) if receiver.mutability.is_some() => Ok(SelfReceiver::Unique),
        Some((_, None)) => Ok(SelfReceiver::Shared),
    }
}

/// Reject `Self` anywhere outside the receiver (signature, generics, body).
fn reject_self_type(method: &syn::ImplItemFn) -> Result<(), String> {
    let sig = &method.sig;
    let mut streams = vec![
        sig.generics.to_token_stream(),
        sig.generics.where_clause.to_token_stream(),
        sig.output.to_token_stream(),
        method.block.to_token_stream(),
    ];
    streams.extend(
        sig.inputs
            .iter()
            .filter(|arg| matches!(arg, syn::FnArg::Typed(_)))
            .map(ToTokens::to_token_stream),
    );
    if streams.into_iter().any(|s| contains_ident(s, "Self")) {
        return Err("`Self` appears in the method signature or body; it names a different type in the extracted item".to_owned());
    }
    Ok(())
}

/// Named fields of a non-generic struct.
fn named_fields(item: &syn::ItemStruct) -> Result<BTreeMap<String, (usize, &syn::Field)>, String> {
    if !item.generics.params.is_empty() || item.generics.where_clause.is_some() {
        return Err(format!(
            "struct `{}` is generic; generic structs are not extracted across structs",
            item.ident
        ));
    }
    let syn::Fields::Named(named) = &item.fields else {
        return Err(format!(
            "struct `{}` is a tuple or unit struct; only named fields are shared",
            item.ident
        ));
    };
    Ok(named
        .named
        .iter()
        .enumerate()
        .filter_map(|(idx, f)| f.ident.as_ref().map(|id| (id.to_string(), (idx, f))))
        .collect())
}

fn type_tokens(ty: &syn::Type) -> String {
    ty.to_token_stream().to_string()
}

fn has_mut_reference(ty: &syn::Type) -> bool {
    struct Finder(bool);
    impl<'ast> Visit<'ast> for Finder {
        fn visit_type_reference(&mut self, r: &'ast syn::TypeReference) {
            self.0 |= r.mutability.is_some();
            syn::visit::visit_type_reference(self, r);
        }
    }
    let mut finder = Finder(false);
    finder.visit_type(ty);
    finder.0
}

/// Last segment of a bare or `std`/`alloc`/`core`-rooted type path.
fn std_type_head(ty: &syn::Type) -> Option<&syn::PathSegment> {
    let syn::Type::Path(p) = ty else {
        return None;
    };
    if p.qself.is_some() {
        return None;
    }
    let segments = &p.path.segments;
    let rooted = segments
        .first()
        .is_some_and(|s| s.ident == "std" || s.ident == "alloc" || s.ident == "core");
    if segments.len() == 1 && p.path.leading_colon.is_none() || segments.len() > 1 && rooted {
        segments.last()
    } else {
        None
    }
}

fn head_in(ty: &syn::Type, names: &[&str]) -> bool {
    std_type_head(ty).is_some_and(|seg| names.iter().any(|n| seg.ident == n))
}

fn method_is_read_only(ty: &syn::Type, method: &str) -> bool {
    if head_in(ty, PRIMITIVES) {
        PRIMITIVE_READ_ONLY_METHODS.contains(&method)
            || PRIMITIVE_READ_ONLY_PREFIXES
                .iter()
                .any(|prefix| method.starts_with(prefix))
    } else {
        head_in(ty, CONTAINERS) && READ_ONLY_METHODS.contains(&method)
    }
}

/// Analyze every use of `self` in `method` (declared on `own`, mirrored on `other`):
/// only `self.<field>` projections of fields both structs declare with identical types are
/// allowed, and each projection is classified as read-only or (conservatively) mutable.
pub(super) fn analyze_self_field_access(
    method: &syn::ImplItemFn,
    own: &syn::ItemStruct,
    other: &syn::ItemStruct,
) -> Result<SelfFieldAccess, String> {
    let receiver = receiver_kind(method)?;
    reject_self_type(method)?;
    let mut scan = SelfScan {
        sites: Vec::new(),
        violation: None,
        mut_depth: 0,
        context: SiteContext::Plain,
    };
    scan.visit_block(&method.block);
    if let Some(why) = scan.violation {
        return Err(why);
    }

    let own_fields = named_fields(own)?;
    let other_fields = named_fields(other)?;
    let mut accessed: BTreeMap<usize, SharedField> = BTreeMap::new();
    for site in &scan.sites {
        let name = site.field.to_string();
        let Some(&(idx, field)) = own_fields.get(&name) else {
            return Err(format!(
                "field `{name}` is not declared by struct `{}`",
                own.ident
            ));
        };
        let Some(&(_, mirror)) = other_fields.get(&name) else {
            return Err(format!(
                "field `{name}` is missing from struct `{}`",
                other.ident
            ));
        };
        let (own_ty, other_ty) = (type_tokens(&field.ty), type_tokens(&mirror.ty));
        if own_ty != other_ty {
            return Err(format!(
                "field `{name}` has type `{own_ty}` in `{}` but `{other_ty}` in `{}`",
                own.ident, other.ident
            ));
        }
        if contains_ident(field.ty.to_token_stream(), "Self") {
            return Err(format!("field `{name}` mentions `Self` in its type"));
        }
        accessed.entry(idx).or_insert_with(|| SharedField {
            ident: site.field.clone(),
            ty: field.ty.clone(),
            mutable: false,
        });
    }
    if accessed.is_empty() {
        return Err(
            "method accesses no `self` fields; it is not a cross-struct field seam".to_owned(),
        );
    }
    if accessed.len() > MAX_SHARED_FIELDS {
        return Err(format!(
            "method accesses {} fields (more than {MAX_SHARED_FIELDS})",
            accessed.len()
        ));
    }

    let mut fields: Vec<SharedField> = accessed.into_values().collect();
    let mut sites = Vec::with_capacity(scan.sites.len());
    for raw in scan.sites {
        let name = raw.field.to_string();
        let Some(field) = fields.iter_mut().find(|f| f.ident == raw.field) else {
            return Err(format!("field `{name}` lost during analysis"));
        };
        let mutable = receiver == SelfReceiver::Unique
            && (raw.in_mut_place
                || has_mut_reference(&field.ty)
                || matches!(&raw.context, SiteContext::MethodReceiver(m) if !method_is_read_only(&field.ty, m)));
        field.mutable |= mutable;
        sites.push(FieldSite {
            field: name,
            start: raw.start,
            end: raw.end,
            context: raw.context,
        });
    }
    Ok(SelfFieldAccess {
        receiver,
        fields,
        sites,
    })
}

// ---------------------------------------------------------------------------
// Locating and pairing methods
// ---------------------------------------------------------------------------

struct Scope<'f> {
    items: &'f [syn::Item],
    struct_a: &'f syn::ItemStruct,
    struct_b: &'f syn::ItemStruct,
    pattern_env: PatternEnv,
}

fn find_struct<'f>(items: &'f [syn::Item], name: &str) -> Result<&'f syn::ItemStruct, String> {
    let found: Vec<&syn::ItemStruct> = items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Struct(s) if s.ident == name => Some(s),
            _ => None,
        })
        .collect();
    match found.as_slice() {
        [s] => Ok(s),
        [] => Err(format!(
            "struct `{name}` is not declared in the target module"
        )),
        _ => Err(format!("struct `{name}` is declared more than once")),
    }
}

fn is_plain_self_ty(imp: &syn::ItemImpl, name: &str) -> bool {
    let syn::Type::Path(p) = imp.self_ty.as_ref() else {
        return false;
    };
    p.qself.is_none()
        && p.path.leading_colon.is_none()
        && p.path.segments.len() == 1
        && p.path
            .segments
            .first()
            .is_some_and(|s| s.ident == name && matches!(s.arguments, syn::PathArguments::None))
}

/// The unique method `method` of a non-generic inherent `impl <ty>` block in `items`.
fn find_inherent_method<'f>(
    items: &'f [syn::Item],
    ty: &str,
    method: &str,
) -> Result<(&'f syn::ItemImpl, &'f syn::ImplItemFn), String> {
    let mut found = Vec::new();
    for item in items {
        let syn::Item::Impl(imp) = item else {
            continue;
        };
        if imp.trait_.is_some() || !is_plain_self_ty(imp, ty) {
            continue;
        }
        for impl_item in &imp.items {
            if let syn::ImplItem::Fn(f) = impl_item
                && f.sig.ident == method
            {
                found.push((imp, f));
            }
        }
    }
    let [(imp, f)] = found.as_slice() else {
        return Err(if found.is_empty() {
            format!("no inherent method `{ty}::{method}` in the target module")
        } else {
            format!("inherent method `{ty}::{method}` is declared more than once")
        });
    };
    if !imp.generics.params.is_empty() || imp.generics.where_clause.is_some() {
        return Err(format!("`impl {ty}` is generic"));
    }
    if f.defaultness.is_some() {
        return Err(format!("`{ty}::{method}` is a specializable `default fn`"));
    }
    Ok((imp, f))
}

fn load_scope<'f>(file: &'f syn::File, t: &CrossStructTarget<'_>) -> Result<Scope<'f>, String> {
    if t.struct_a == t.struct_b {
        return Err("cross-struct extraction needs two distinct structs".to_owned());
    }
    let items = module_items(file, t.module).ok_or_else(|| {
        format!(
            "inline module `{}` cannot be located uniquely",
            t.module.join("::")
        )
    })?;
    let struct_a = find_struct(items, t.struct_a)?;
    let struct_b = find_struct(items, t.struct_b)?;
    named_fields(struct_a)?;
    named_fields(struct_b)?;
    let pattern_env = FileImportEnv::from_file(&syn::File {
        shebang: None,
        attrs: Vec::new(),
        items: items.to_vec(),
    })
    .pattern_env();
    Ok(Scope {
        items,
        struct_a,
        struct_b,
        pattern_env,
    })
}

/// A strictly alpha-equivalent method pair touching only shared fields.
struct MethodPair<'f> {
    imp_a: &'f syn::ItemImpl,
    a: &'f syn::ImplItemFn,
    b: &'f syn::ImplItemFn,
    access: SelfFieldAccess,
}

fn method_pair<'f>(
    scope: &Scope<'f>,
    method_a: &str,
    method_b: &str,
) -> Result<MethodPair<'f>, String> {
    let (name_a, name_b) = (
        scope.struct_a.ident.to_string(),
        scope.struct_b.ident.to_string(),
    );
    let (imp_a, a) = find_inherent_method(scope.items, &name_a, method_a)?;
    let (_, b) = find_inherent_method(scope.items, &name_b, method_b)?;
    let context = |why: String| format!("`{name_a}::{method_a}` / `{name_b}::{method_b}`: {why}");
    let access = analyze_self_field_access(a, scope.struct_a, scope.struct_b).map_err(context)?;
    let mirror = analyze_self_field_access(b, scope.struct_b, scope.struct_a).map_err(context)?;
    if access.receiver != mirror.receiver {
        return Err(context("method receivers differ".to_owned()));
    }
    let shape = |acc: &SelfFieldAccess| -> BTreeSet<(String, bool)> {
        acc.fields.iter().map(|f| (f.name(), f.mutable)).collect()
    };
    if shape(&access) != shape(&mirror) {
        return Err(context(
            "methods access different fields or mutate them differently".to_owned(),
        ));
    }
    let (view_a, view_b) = (method_view(a), method_view(b));
    match check_strict_alpha_equivalence(
        &view_a.func,
        &scope.pattern_env,
        &view_b.func,
        &scope.pattern_env,
    ) {
        EquivalenceCheck::StrictMatch => {}
        EquivalenceCheck::LiteralOnlyDivergence(_) => {
            return Err(context("methods differ in literals".to_owned()));
        }
        EquivalenceCheck::NotEquivalent(why) => return Err(context(why)),
    }
    if is_thin_delegation_block(&a.block) || is_thin_delegation_block(&b.block) {
        return Err(context(
            "method body is already a direct delegation call".to_owned(),
        ));
    }
    if is_trivial_field_getter_block(&a.block) || is_trivial_field_getter_block(&b.block) {
        return Err(context("method body is a trivial field getter".to_owned()));
    }
    Ok(MethodPair {
        imp_a,
        a,
        b,
        access,
    })
}

// ---------------------------------------------------------------------------
// Rendering helpers
// ---------------------------------------------------------------------------

fn byte(src: &str, lc: LineColumn, what: &str) -> Result<usize, String> {
    line_col_to_byte_offset(src, lc).ok_or_else(|| format!("unable to map {what} offset"))
}

fn source_of<T: Spanned>(src: &str, node: &T, what: &str) -> Result<String, String> {
    let span = node.span();
    let (start, end) = (byte(src, span.start(), what)?, byte(src, span.end(), what)?);
    src.get(start..end)
        .map(str::to_owned)
        .ok_or_else(|| format!("{what} span is inconsistent"))
}

/// Apply non-overlapping `edits` (absolute byte spans) to `src[start..end]`.
fn splice(
    src: &str,
    start: usize,
    end: usize,
    mut edits: Vec<(usize, usize, String)>,
) -> Result<String, String> {
    let mut text = src
        .get(start..end)
        .ok_or_else(|| "method span is inconsistent".to_owned())?
        .to_owned();
    edits.sort_by_key(|&(s, e, _)| std::cmp::Reverse((s, e)));
    let mut prev_start = end;
    for (s, e, replacement) in edits {
        if s < start || e > prev_start || s > e {
            return Err("method rewrite spans overlap or leave the method".to_owned());
        }
        let range = s - start..e - start;
        if !text.is_char_boundary(range.start) || !text.is_char_boundary(range.end) {
            return Err("method rewrite span splits a UTF-8 character".to_owned());
        }
        text.replace_range(range, &replacement);
        prev_start = s;
    }
    Ok(text)
}

/// Replace the `from` indentation prefix of every line after the first with `to`.
fn reindent(text: &str, from: &str, to: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for (idx, line) in text.split_inclusive('\n').enumerate() {
        match line.strip_prefix(from) {
            Some(rest) if idx > 0 && !rest.trim().is_empty() => {
                out.push_str(to);
                out.push_str(rest);
            }
            _ => out.push_str(line),
        }
    }
    out
}

/// Whether re-indenting the method could change a string literal's contents.
fn has_multiline_literal(stream: TokenStream) -> bool {
    stream.into_iter().any(|tree| match tree {
        TokenTree::Literal(l) => l.span().start().line != l.span().end().line,
        TokenTree::Group(g) => has_multiline_literal(g.stream()),
        TokenTree::Ident(_) | TokenTree::Punct(_) => false,
    })
}

/// Copyable outer attributes of `method`, one per line at `indent`.
fn copyable_attrs(src: &str, method: &syn::ImplItemFn, indent: &str) -> Result<String, String> {
    let mut out = String::new();
    for attr in &method.attrs {
        let copy = matches!(attr.style, syn::AttrStyle::Outer)
            && attr_name(attr).is_some_and(|n| COPYABLE_FN_ATTRS.contains(&n.as_str()));
        if copy {
            out.push_str(indent);
            out.push_str(&source_of(src, attr, "attribute")?);
            out.push('\n');
        }
    }
    Ok(out)
}

fn literal_words(text: &str, out: &mut BTreeSet<String>) {
    let mut word = String::new();
    for c in text.chars().chain(std::iter::once(' ')) {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
        } else if !word.is_empty() {
            out.insert(std::mem::take(&mut word));
        }
    }
}

/// Names a binding introduced into `method`'s body could capture or shadow: every
/// identifier except member names after a single `.`, plus every word in a literal
/// (inline format captures).
fn scope_names(stream: TokenStream, out: &mut BTreeSet<String>) {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    let dot = |j: usize| matches!(trees.get(j), Some(TokenTree::Punct(p)) if p.as_char() == '.');
    for (idx, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(id) => {
                let member = idx >= 1 && dot(idx - 1) && !(idx >= 2 && dot(idx - 2));
                if !member {
                    out.insert(id.unraw().to_string());
                }
            }
            TokenTree::Group(g) => scope_names(g.stream(), out),
            TokenTree::Literal(l) => literal_words(&l.to_string(), out),
            TokenTree::Punct(_) => {}
        }
    }
}

/// [`scope_names`] of a method's signature and body (attributes such as doc comments
/// cannot be captured by a binding).
fn method_scope_names(method: &syn::ImplItemFn, out: &mut BTreeSet<String>) {
    scope_names(method.sig.to_token_stream(), out);
    scope_names(method.block.to_token_stream(), out);
}

/// Method-namespace names of `file`: declared `fn`s and called `.name(` / `.name::<`.
fn method_namespace(stream: TokenStream, out: &mut BTreeSet<String>) {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    let punct =
        |j: usize, c: char| matches!(trees.get(j), Some(TokenTree::Punct(p)) if p.as_char() == c);
    for (idx, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(id) => {
                let declared =
                    idx >= 1 && matches!(&trees[idx - 1], TokenTree::Ident(f) if f == "fn");
                let called = idx >= 1
                    && punct(idx - 1, '.')
                    && (punct(idx + 1, ':')
                        || matches!(trees.get(idx + 1), Some(TokenTree::Group(g)) if g.delimiter() == proc_macro2::Delimiter::Parenthesis));
                if declared || called {
                    out.insert(id.unraw().to_string());
                }
            }
            TokenTree::Group(g) => method_namespace(g.stream(), out),
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

/// `base` if unused, else `base_<suffix>`, `base_<suffix>_2`, ...; the result is reserved.
fn fresh(base: &str, suffix: &str, used: &mut BTreeSet<String>) -> String {
    let name = std::iter::once(base.to_owned())
        .chain(std::iter::once(format!("{base}_{suffix}")))
        .chain((2usize..).map(|n| format!("{base}_{suffix}_{n}")))
        .find(|n| !used.contains(n))
        .unwrap_or_else(|| base.to_owned());
    used.insert(name.clone());
    name
}

/// Field binding name base: the field name, or `<name>_field` for raw identifiers.
fn binding_base(field: &syn::Ident) -> String {
    let unraw = field.unraw().to_string();
    if field.to_string().starts_with("r#") {
        format!("{unraw}_field")
    } else {
        unraw
    }
}

/// A reference binding standing in for `self.<field>`.
struct Binding {
    name: String,
    mutable: bool,
    /// Narrowed to `&[T]` / `&str`; every site is a slice/str method receiver or index.
    narrowed: bool,
    ty: syn::Type,
}

fn render_site(site: &FieldSite, binding: &Binding) -> (LineColumn, LineColumn, String) {
    let b = &binding.name;
    match &site.context {
        SiteContext::Plain => (site.start, site.end, format!("*{b}")),
        SiteContext::Projection => (site.start, site.end, b.clone()),
        SiteContext::Postfix => (site.start, site.end, format!("(*{b})")),
        SiteContext::SharedRef(amp) if !binding.mutable => (*amp, site.end, b.clone()),
        SiteContext::SharedRef(_) => (site.start, site.end, format!("*{b}")),
        SiteContext::MethodReceiver(m) => {
            let bare = binding.narrowed
                || head_in(&binding.ty, CONTAINERS) && !REF_SHADOWED_METHODS.contains(&m.as_str());
            let text = if bare { b.clone() } else { format!("(*{b})") };
            (site.start, site.end, text)
        }
    }
}

/// Byte edits rewriting every `self.<field>` of `access` through `bindings`.
fn site_edits(
    src: &str,
    access: &SelfFieldAccess,
    bindings: &BTreeMap<String, Binding>,
) -> Result<Vec<(usize, usize, String)>, String> {
    access
        .sites
        .iter()
        .map(|site| {
            let binding = bindings
                .get(&site.field)
                .ok_or_else(|| format!("no binding for field `{}`", site.field))?;
            let (start, end, text) = render_site(site, binding);
            Ok((
                byte(src, start, "field projection")?,
                byte(src, end, "field projection")?,
                text,
            ))
        })
        .collect()
}

/// Narrowed parameter type (`[T]` or `str`) for a read-only `Vec<T>`/`String` field whose
/// every use resolves identically on the slice type.
fn narrowed_type(
    src: &str,
    field: &SharedField,
    sites: &[&FieldSite],
) -> Result<Option<String>, String> {
    if field.mutable {
        return Ok(None);
    }
    let Some(head) = std_type_head(&field.ty) else {
        return Ok(None);
    };
    let (target, allowed) = match &head.arguments {
        syn::PathArguments::None if head.ident == "String" => ("str".to_owned(), STR_METHODS),
        syn::PathArguments::AngleBracketed(args) if head.ident == "Vec" && args.args.len() == 1 => {
            let Some(syn::GenericArgument::Type(elem)) = args.args.first() else {
                return Ok(None);
            };
            (
                format!("[{}]", source_of(src, elem, "element type")?),
                SLICE_METHODS,
            )
        }
        _ => return Ok(None),
    };
    let all_ok = sites.iter().all(|site| match &site.context {
        SiteContext::Projection => true,
        SiteContext::MethodReceiver(m) => allowed.contains(&m.as_str()),
        _ => false,
    });
    Ok(all_ok.then_some(target))
}

/// Body-replacement edits delegating `method` to `call`, stripping unused `mut` binding
/// qualifiers on forwarding parameters.
fn delegate_edits(
    t: &CrossStructTarget<'_>,
    method: &syn::ImplItemFn,
    call: &str,
    description: String,
) -> Result<Vec<FileEdit>, String> {
    let strip_self_mut = !call.contains("&mut self");
    let mut edits = super::edits::strip_unused_mut_param_edits(
        t.repo,
        t.path,
        t.src,
        &method.sig,
        strip_self_mut,
    );
    let (start_byte, end_byte) = block_byte_span(t.src, &method.block)?;
    let indent = line_indent_at_offset(t.src, start_byte);
    edits.push(FileEdit {
        repo: t.repo.to_owned(),
        path: t.path.to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement: format!("{{\n{indent}    {call}\n{indent}}}"),
        description,
    });
    Ok(edits)
}

fn insert_after_impl(
    t: &CrossStructTarget<'_>,
    imp: &syn::ItemImpl,
    text: &str,
    description: String,
) -> Result<FileEdit, String> {
    let at = byte(t.src, imp.brace_token.span.close().end(), "impl end")?;
    Ok(FileEdit {
        repo: t.repo.to_owned(),
        path: t.path.to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte: at,
        end_byte: at,
        replacement: format!("\n\n{text}"),
        description,
    })
}

/// Apply `edits`, require the result to parse, and run `check` on the parsed module.
fn finish(
    t: &CrossStructTarget<'_>,
    generated: String,
    edits: Vec<FileEdit>,
    summary: String,
    check: impl FnOnce(&[syn::Item]) -> Result<(), String>,
) -> Result<CrossStructPlan, String> {
    let refs: Vec<&FileEdit> = edits.iter().collect();
    let rewritten = apply_file_edits(Some(t.src), &refs)?;
    let parsed = syn::parse_file(&rewritten)
        .map_err(|e| format!("rewritten `{}` does not parse: {e}", t.path))?;
    let items = module_items(&parsed, t.module)
        .ok_or_else(|| "rewritten target module cannot be located".to_owned())?;
    check(items)?;
    Ok(CrossStructPlan {
        generated,
        edits,
        rewritten,
        summary,
    })
}

fn impl_indent(src: &str, imp: &syn::ItemImpl) -> Result<String, String> {
    Ok(line_indent_at_offset(
        src,
        byte(src, imp.impl_token.span.start(), "impl")?,
    ))
}

/// Source text of `method` from its first signature token through its body, with
/// `edits` applied and re-indented from the method's indentation to `indent`.
fn method_text(
    src: &str,
    method: &syn::ImplItemFn,
    edits: Vec<(usize, usize, String)>,
    indent: &str,
) -> Result<String, String> {
    let start = byte(src, first_sig_token_span(&method.sig).start(), "signature")?;
    let (_, end) = block_byte_span(src, &method.block)?;
    let text = splice(src, start, end, edits)?;
    let own_indent = line_indent_at_offset(src, start);
    let text = if has_multiline_literal(method.to_token_stream()) {
        text
    } else {
        reindent(&text, &own_indent, indent)
    };
    Ok(format!(
        "{}{indent}{text}",
        copyable_attrs(src, method, indent)?
    ))
}

// ---------------------------------------------------------------------------
// Strategy A: free field helper
// ---------------------------------------------------------------------------

/// Whether a return type provably carries no (possibly elided) lifetime, so a free helper
/// with several reference parameters returns exactly the original type.
fn lifetime_free(ty: &syn::Type, local_types: &BTreeSet<String>) -> bool {
    match ty {
        syn::Type::Path(p) => p.qself.is_none() && path_lifetime_free(ty, &p.path, local_types),
        syn::Type::Tuple(t) => t.elems.iter().all(|e| lifetime_free(e, local_types)),
        syn::Type::Array(a) => lifetime_free(&a.elem, local_types),
        syn::Type::Paren(p) => lifetime_free(&p.elem, local_types),
        syn::Type::Group(g) => lifetime_free(&g.elem, local_types),
        syn::Type::Ptr(p) => lifetime_free(&p.elem, local_types),
        syn::Type::Never(_) => true,
        syn::Type::Reference(r) => {
            r.lifetime.as_ref().is_some_and(|l| l.ident == "static")
                && lifetime_free(&r.elem, local_types)
        }
        _ => false,
    }
}

fn path_lifetime_free(ty: &syn::Type, path: &syn::Path, local_types: &BTreeSet<String>) -> bool {
    let known_std = std_type_head(ty).is_some_and(|seg| {
        [PRIMITIVES, CONTAINERS, OWNED_STD]
            .iter()
            .any(|set| set.iter().any(|n| seg.ident == n))
    });
    let local = path.leading_colon.is_none()
        && path.segments.len() == 1
        && path
            .segments
            .first()
            .is_some_and(|s| local_types.contains(&s.ident.to_string()));
    if !known_std && !local {
        return false;
    }
    path.segments.iter().all(|seg| match &seg.arguments {
        syn::PathArguments::None => true,
        syn::PathArguments::AngleBracketed(args) => args.args.iter().all(|arg| match arg {
            syn::GenericArgument::Type(t) => lifetime_free(t, local_types),
            syn::GenericArgument::Lifetime(l) => l.ident == "static",
            syn::GenericArgument::Const(_) => true,
            syn::GenericArgument::AssocType(a) => lifetime_free(&a.ty, local_types),
            _ => false,
        }),
        syn::PathArguments::Parenthesized(_) => false,
    })
}

/// Module-local type names without lifetime parameters, plus the method's type params.
fn lifetime_free_names(items: &[syn::Item], method: &syn::ImplItemFn) -> BTreeSet<String> {
    let no_lifetimes = |g: &syn::Generics| g.lifetimes().next().is_none();
    let mut names: BTreeSet<String> = items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Struct(s) if no_lifetimes(&s.generics) => Some(s.ident.to_string()),
            syn::Item::Enum(e) if no_lifetimes(&e.generics) => Some(e.ident.to_string()),
            syn::Item::Union(u) if no_lifetimes(&u.generics) => Some(u.ident.to_string()),
            syn::Item::Type(t) if no_lifetimes(&t.generics) => Some(t.ident.to_string()),
            _ => None,
        })
        .collect();
    names.extend(
        method
            .sig
            .generics
            .type_params()
            .map(|p| p.ident.to_string()),
    );
    names
}

/// Strategy A: extract the shared body of `struct_a::method_a` / `struct_b::method_b` into
/// a private free helper taking one reference per accessed field, and delegate both
/// methods to it.
pub fn plan_cross_struct_field_helper(
    target: &CrossStructTarget<'_>,
    method_a: &str,
    method_b: &str,
) -> Result<CrossStructPlan, String> {
    let file = syn::parse_file(target.src).map_err(|e| format!("source does not parse: {e}"))?;
    let scope = load_scope(&file, target)?;
    let pair = method_pair(&scope, method_a, method_b)?;
    let src = target.src;
    let sig = &pair.a.sig;

    if let syn::ReturnType::Type(_, ty) = &sig.output
        && !lifetime_free(ty, &lifetime_free_names(scope.items, pair.a))
    {
        return Err(format!(
            "return type `{}` may borrow from `self`; a free helper with several reference parameters cannot elide that lifetime",
            ty.to_token_stream()
        ));
    }
    let body_tokens = block_body_token_count(&pair.a.block);
    if body_tokens < MIN_FIELD_HELPER_BODY_TOKENS {
        return Err(format!(
            "`{}::{method_a}` / `{}::{method_b}`: method body has only {body_tokens} tokens (minimum {MIN_FIELD_HELPER_BODY_TOKENS} required for a field helper)",
            target.struct_a, target.struct_b
        ));
    }

    let mut used = BTreeSet::new();
    method_scope_names(pair.a, &mut used);
    let name = helper_name(&sig.ident, &file_idents(&file), &BTreeSet::new());
    used.insert(name.clone());

    let mut bindings = BTreeMap::new();
    let mut params = Vec::new();
    let mut args = Vec::new();
    for field in &pair.access.fields {
        let binding = fresh(&binding_base(&field.ident), "field", &mut used);
        let sites: Vec<&FieldSite> = pair
            .access
            .sites
            .iter()
            .filter(|s| s.field == field.name())
            .collect();
        let narrowed = narrowed_type(src, field, &sites)?;
        let ty_text = match &narrowed {
            Some(t) => t.clone(),
            None => source_of(src, &field.ty, "field type")?,
        };
        let amp = if field.mutable { "&mut " } else { "&" };
        params.push(format!("{binding}: {amp}{ty_text}"));
        args.push(format!("{amp}self.{}", field.ident));
        bindings.insert(
            field.name(),
            Binding {
                name: binding,
                mutable: field.mutable,
                narrowed: narrowed.is_some(),
                ty: field.ty.clone(),
            },
        );
    }

    let receiver = sig
        .receiver()
        .ok_or_else(|| "method lost its receiver".to_owned())?;
    let mut edits = site_edits(src, &pair.access, &bindings)?;
    edits.push((
        byte(src, sig.ident.span().start(), "method name")?,
        byte(src, sig.ident.span().end(), "method name")?,
        name.clone(),
    ));
    edits.push((
        byte(src, receiver.span().start(), "receiver")?,
        byte(src, receiver.span().end(), "receiver")?,
        params.join(", "),
    ));
    if let Some(abi) = &sig.abi {
        edits.push((
            byte(src, abi.extern_token.span.start(), "abi")?,
            byte(src, sig.fn_token.span.start(), "fn keyword")?,
            String::new(),
        ));
    }
    let indent = impl_indent(src, pair.imp_a)?;
    let helper = method_text(src, pair.a, edits, &indent)?;

    let (a_name, b_name) = (target.struct_a, target.struct_b);
    let arg_refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let mut file_edits = Vec::new();
    for (owner, method) in [(a_name, pair.a), (b_name, pair.b)] {
        let call = build_delegation_call(&name, &method_view(method).func.sig, &arg_refs, &[])?;
        file_edits.extend(delegate_edits(
            target,
            method,
            &call,
            format!(
                "Delegate `{owner}::{}` to field helper `{name}`",
                method.sig.ident
            ),
        )?);
    }
    file_edits.push(insert_after_impl(
        target,
        pair.imp_a,
        &helper,
        format!("Insert shared field helper `{name}`"),
    )?);
    let summary = format!(
        "Extract `{a_name}::{method_a}` / `{b_name}::{method_b}` into field helper `{name}` over {}",
        pair.access
            .fields
            .iter()
            .map(|f| format!("`{}`", f.ident))
            .collect::<Vec<_>>()
            .join(", ")
    );
    finish(target, name.clone(), file_edits, summary, |items| {
        let helper = items.iter().find_map(|item| match item {
            syn::Item::Fn(f) if f.sig.ident == name.as_str() => Some(f),
            _ => None,
        });
        match helper {
            Some(f)
                if !contains_ident(f.to_token_stream(), "self")
                    && !contains_ident(f.to_token_stream(), "Self") =>
            {
                Ok(())
            }
            Some(_) => Err(format!("generated helper `{name}` still mentions `self`")),
            None => Err(format!(
                "generated helper `{name}` is missing from the rewritten module"
            )),
        }
    })
}

// ---------------------------------------------------------------------------
// Strategy B: shared trait with default methods
// ---------------------------------------------------------------------------

/// Accessor method names for one shared field.
struct Accessors {
    field: SharedField,
    shared: Option<String>,
    unique: Option<String>,
}

/// Strategy B: move two or more shared methods (same names on both structs) into default
/// methods of a private trait with per-field accessors, implement it for both structs,
/// and delegate every method through `<Self as Trait>::m(self, ..)`.
pub fn plan_cross_struct_trait_extract(
    target: &CrossStructTarget<'_>,
    methods: &[&str],
) -> Result<CrossStructPlan, String> {
    let distinct: BTreeSet<&str> = methods.iter().copied().collect();
    if distinct.len() < 2 || distinct.len() != methods.len() {
        return Err("trait extraction needs two or more distinct shared methods".to_owned());
    }
    let file = syn::parse_file(target.src).map_err(|e| format!("source does not parse: {e}"))?;
    let scope = load_scope(&file, target)?;
    if scope
        .items
        .iter()
        .any(|item| matches!(item, syn::Item::Mod(m) if m.content.is_none()))
    {
        return Err("module declares out-of-line child modules, which could glob-import the generated trait and make its method names ambiguous".to_owned());
    }
    let src = target.src;
    let pairs = methods
        .iter()
        .map(|m| method_pair(&scope, m, m))
        .collect::<Result<Vec<_>, String>>()?;

    // Union of accessed fields in struct-A declaration order: (shared use, mutable use).
    let order = named_fields(scope.struct_a)?;
    let mut uses: BTreeMap<usize, (SharedField, bool, bool)> = BTreeMap::new();
    for pair in &pairs {
        let (a, sig) = (pair.a, &pair.a.sig);
        if sig.constness.is_some() || sig.asyncness.is_some() || sig.abi.is_some() {
            return Err(format!(
                "`{}` is `const`, `async`, or `extern`; trait default methods cannot mirror it",
                a.sig.ident
            ));
        }
        if let syn::ReturnType::Type(_, ty) = &sig.output
            && contains_ident(ty.to_token_stream(), "impl")
        {
            return Err(format!(
                "`{}` returns `impl Trait`, whose captures differ in a trait",
                a.sig.ident
            ));
        }
        let mutated = pair.access.fields.iter().any(|f| f.mutable);
        if mutated && pair.access.fields.len() > 1 {
            return Err(format!(
                "`{}` mutates a field while touching {} fields; per-field trait accessors cannot hand out disjoint borrows",
                a.sig.ident,
                pair.access.fields.len()
            ));
        }
        for field in &pair.access.fields {
            let (idx, _) = order.get(&field.name()).ok_or_else(|| {
                format!(
                    "field `{}` vanished from `{}`",
                    field.ident, target.struct_a
                )
            })?;
            let entry = uses
                .entry(*idx)
                .or_insert_with(|| (field.clone(), false, false));
            entry.1 |= !field.mutable;
            entry.2 |= field.mutable;
        }
    }
    if uses.len() > MAX_SHARED_FIELDS {
        return Err(format!(
            "shared methods access {} fields (more than {MAX_SHARED_FIELDS})",
            uses.len()
        ));
    }

    // Generated names: trait (unique in the file), accessors (unique in method namespace).
    let idents = file_idents(&file);
    let base = format!(
        "{}{}Shared",
        scope.struct_a.ident.unraw(),
        scope.struct_b.ident.unraw()
    );
    let trait_name = std::iter::once(base.clone())
        .chain((2usize..).map(|n| format!("{base}{n}")))
        .find(|n| !idents.contains(n))
        .unwrap_or(base);
    let mut taken = BTreeSet::new();
    method_namespace(file.to_token_stream(), &mut taken);
    taken.extend(methods.iter().map(|m| (*m).to_owned()));
    let accessors: Vec<Accessors> = uses
        .into_values()
        .map(|(field, shared, unique)| {
            let stem = field.ident.unraw().to_string();
            Accessors {
                shared: shared.then(|| fresh(&stem, "ref", &mut taken)),
                unique: unique.then(|| fresh(&format!("{stem}_mut"), "field", &mut taken)),
                field,
            }
        })
        .collect();

    let indent = impl_indent(src, pairs[0].imp_a)?;
    let member = format!("{indent}    ");
    let mut decls = Vec::new();
    let mut impl_bodies = Vec::new();
    for acc in &accessors {
        let ty = source_of(src, &acc.field.ty, "field type")?;
        let name = &acc.field.ident;
        if let Some(get) = &acc.shared {
            decls.push(format!("{member}fn {get}(&self) -> &{ty};"));
            impl_bodies.push(format!(
                "{member}fn {get}(&self) -> &{ty} {{\n{member}    &self.{name}\n{member}}}"
            ));
        }
        if let Some(get) = &acc.unique {
            decls.push(format!("{member}fn {get}(&mut self) -> &mut {ty};"));
            impl_bodies.push(format!("{member}fn {get}(&mut self) -> &mut {ty} {{\n{member}    &mut self.{name}\n{member}}}"));
        }
    }

    let mut defaults = Vec::new();
    let mut file_edits = Vec::new();
    for pair in &pairs {
        let mut used = BTreeSet::new();
        method_scope_names(pair.a, &mut used);
        let body_start = byte(
            src,
            pair.a.block.brace_token.span.open().end(),
            "body start",
        )?;
        let own_indent = line_indent_at_offset(
            src,
            byte(src, first_sig_token_span(&pair.a.sig).start(), "signature")?,
        );
        let mut lets = String::new();
        let mut bindings = BTreeMap::new();
        for field in &pair.access.fields {
            let acc = accessors
                .iter()
                .find(|a| a.field.ident == field.ident)
                .ok_or_else(|| format!("no accessor for field `{}`", field.ident))?;
            let getter = if field.mutable {
                &acc.unique
            } else {
                &acc.shared
            };
            let getter = getter
                .as_ref()
                .ok_or_else(|| format!("no accessor for field `{}`", field.ident))?;
            let binding = fresh(&binding_base(&field.ident), "field", &mut used);
            lets.push_str(&format!(
                "\n{own_indent}    let {binding} = self.{getter}();"
            ));
            bindings.insert(
                field.name(),
                Binding {
                    name: binding,
                    mutable: field.mutable,
                    narrowed: false,
                    ty: field.ty.clone(),
                },
            );
        }
        let mut edits = site_edits(src, &pair.access, &bindings)?;
        edits.push((body_start, body_start, lets));
        defaults.push(method_text(src, pair.a, edits, &member)?);

        let m = &pair.a.sig.ident;
        for (owner, method) in [(target.struct_a, pair.a), (target.struct_b, pair.b)] {
            let call = build_delegation_call(
                &format!("<Self as {trait_name}>::{m}"),
                &method_view(method).func.sig,
                &["self"],
                &[],
            )?;
            file_edits.extend(delegate_edits(
                target,
                method,
                &call,
                format!("Delegate `{owner}::{m}` to `{trait_name}::{m}`"),
            )?);
        }
    }

    let trait_text = format!(
        "{indent}trait {trait_name} {{\n{}\n\n{}\n{indent}}}",
        decls.join("\n"),
        defaults.join("\n\n")
    );
    let impl_for = |ty: &str| {
        format!(
            "{indent}impl {trait_name} for {ty} {{\n{}\n{indent}}}",
            impl_bodies.join("\n\n")
        )
    };
    let generated = format!(
        "{trait_text}\n\n{}\n\n{}",
        impl_for(target.struct_a),
        impl_for(target.struct_b)
    );
    file_edits.push(insert_after_impl(
        target,
        pairs[0].imp_a,
        &generated,
        format!("Insert shared trait `{trait_name}` and its impls"),
    )?);
    let summary = format!(
        "Extract {} shared method(s) of `{}` / `{}` into trait `{trait_name}` with {} field accessor(s)",
        pairs.len(),
        target.struct_a,
        target.struct_b,
        decls.len()
    );
    finish(target, trait_name.clone(), file_edits, summary, |items| {
        let impls = items
            .iter()
            .filter(|item| {
                matches!(item, syn::Item::Impl(imp) if imp.trait_.as_ref().is_some_and(|(_, p, _)| p.is_ident(&trait_name)))
            })
            .count();
        let declared = items
            .iter()
            .any(|item| matches!(item, syn::Item::Trait(t) if t.ident == trait_name.as_str()));
        if declared && impls == 2 {
            Ok(())
        } else {
            Err(format!(
                "generated trait `{trait_name}` or its two impls are missing"
            ))
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn target<'a>(src: &'a str, a: &'a str, b: &'a str) -> CrossStructTarget<'a> {
        CrossStructTarget {
            repo: "demo",
            path: "src/lib.rs",
            src,
            module: &[],
            struct_a: a,
            struct_b: b,
        }
    }

    const WALKERS: &str = r#"pub struct WalkerA {
    prefix: Vec<String>,
    depth: usize,
    seen: u64,
}

pub struct WalkerB {
    label: String,
    prefix: Vec<String>,
    depth: usize,
}

impl WalkerA {
    /// Qualify `name` under the current prefix.
    pub fn qualify(&self, name: &str) -> String {
        let mut out = self.prefix.join("::");
        if self.depth > 0 && !self.prefix.is_empty() {
            out.push_str("::");
        }
        out.push_str(name);
        out
    }

    pub fn enter(&mut self, segment: &str) {
        self.prefix.push(segment.to_owned());
        self.depth += 1;
    }

    pub fn is_root(&self) -> bool {
        self.depth == 0 && self.prefix.is_empty()
    }
}

impl WalkerB {
    pub fn qualify(&self, ident: &str) -> String {
        let mut text = self.prefix.join("::");
        if self.depth > 0 && !self.prefix.is_empty() {
            text.push_str("::");
        }
        text.push_str(ident);
        text
    }

    pub fn enter(&mut self, part: &str) {
        self.prefix.push(part.to_owned());
        self.depth += 1;
    }

    pub fn is_root(&self) -> bool {
        self.depth == 0 && self.prefix.is_empty()
    }
}
"#;

    fn item_struct(src: &str, name: &str) -> syn::ItemStruct {
        let file = syn::parse_file(src).unwrap();
        file.items
            .into_iter()
            .find_map(|i| match i {
                syn::Item::Struct(s) if s.ident == name => Some(s),
                _ => None,
            })
            .unwrap()
    }

    fn impl_method(src: &str, ty: &str, name: &str) -> syn::ImplItemFn {
        let file = syn::parse_file(src).unwrap();
        let (_, f) = find_inherent_method(&file.items, ty, name).unwrap();
        f.clone()
    }

    #[test]
    fn field_access_analysis_classifies_reads_and_writes() {
        let (a, b) = (
            item_struct(WALKERS, "WalkerA"),
            item_struct(WALKERS, "WalkerB"),
        );
        let qualify =
            analyze_self_field_access(&impl_method(WALKERS, "WalkerA", "qualify"), &a, &b).unwrap();
        assert_eq!(qualify.receiver, SelfReceiver::Shared);
        let shape: Vec<(String, bool)> = qualify
            .fields
            .iter()
            .map(|f| (f.name(), f.mutable))
            .collect();
        assert_eq!(
            shape,
            vec![("prefix".to_owned(), false), ("depth".to_owned(), false)]
        );
        assert_eq!(qualify.sites.len(), 3);

        let enter =
            analyze_self_field_access(&impl_method(WALKERS, "WalkerA", "enter"), &a, &b).unwrap();
        assert_eq!(enter.receiver, SelfReceiver::Unique);
        let shape: Vec<(String, bool)> =
            enter.fields.iter().map(|f| (f.name(), f.mutable)).collect();
        assert_eq!(
            shape,
            vec![("prefix".to_owned(), true), ("depth".to_owned(), true)]
        );

        // Read-only std methods under `&mut self` stay shared borrows.
        let src = "struct A { v: Vec<u8>, n: usize }\nstruct B { v: Vec<u8>, n: usize }\nimpl A {\n    fn f(&mut self) -> usize { let k = self.v.len(); self.n = k; if let Some(ref mut x) = self.v.first().copied() { *x += 1; } k }\n}\n";
        let access = analyze_self_field_access(
            &impl_method(src, "A", "f"),
            &item_struct(src, "A"),
            &item_struct(src, "B"),
        )
        .unwrap();
        let shape: Vec<(String, bool)> = access
            .fields
            .iter()
            .map(|f| (f.name(), f.mutable))
            .collect();
        assert_eq!(shape, vec![("v".to_owned(), true), ("n".to_owned(), true)]);
        let src_ro = "struct A { v: Vec<u8>, n: usize }\nstruct B { v: Vec<u8>, n: usize }\nimpl A {\n    fn f(&mut self) -> usize { let k = self.v.len(); self.n = k; k }\n}\n";
        let access = analyze_self_field_access(
            &impl_method(src_ro, "A", "f"),
            &item_struct(src_ro, "A"),
            &item_struct(src_ro, "B"),
        )
        .unwrap();
        let shape: Vec<(String, bool)> = access
            .fields
            .iter()
            .map(|f| (f.name(), f.mutable))
            .collect();
        assert_eq!(shape, vec![("v".to_owned(), false), ("n".to_owned(), true)]);
    }

    #[test]
    fn field_helper_extracts_read_only_method_and_delegates_both_structs() {
        let plan = plan_cross_struct_field_helper(
            &target(WALKERS, "WalkerA", "WalkerB"),
            "qualify",
            "qualify",
        )
        .unwrap();
        let out = &plan.rewritten;
        assert_eq!(plan.generated, "qualify_shared");
        assert!(
            out.contains(
                "/// Qualify `name` under the current prefix.\nfn qualify_shared(prefix: &[String], depth: &usize, name: &str) -> String {\n    let mut out = prefix.join(\"::\");\n    if *depth > 0 && !prefix.is_empty() {"
            ),
            "{out}"
        );
        assert!(out.contains("pub fn qualify(&self, name: &str) -> String {\n        qualify_shared(&self.prefix, &self.depth, name)\n    }"), "{out}");
        assert!(out.contains("pub fn qualify(&self, ident: &str) -> String {\n        qualify_shared(&self.prefix, &self.depth, ident)\n    }"), "{out}");
        assert_eq!(plan.edits.len(), 3);
        assert!(syn::parse_file(out).is_ok());
    }

    #[test]
    fn field_helper_passes_mutated_fields_by_unique_reference() {
        let plan = plan_cross_struct_field_helper(
            &target(WALKERS, "WalkerA", "WalkerB"),
            "enter",
            "enter",
        )
        .unwrap();
        let out = &plan.rewritten;
        assert!(
            out.contains("fn enter_shared(prefix: &mut Vec<String>, depth: &mut usize, segment: &str) {\n    prefix.push(segment.to_owned());\n    *depth += 1;\n}"),
            "{out}"
        );
        assert!(
            out.contains("enter_shared(&mut self.prefix, &mut self.depth, segment)"),
            "{out}"
        );
        assert!(
            out.contains("enter_shared(&mut self.prefix, &mut self.depth, part)"),
            "{out}"
        );
    }

    #[test]
    fn unknown_primitive_methods_under_unique_self_are_treated_as_mutating() {
        let src = "use std::ops::AddAssign;\n\nstruct A { count: u64, id: u32 }\nstruct B { id: u32, count: u64 }\nimpl A {\n    fn bump(&mut self, by: u64) -> u64 {\n        self.count.add_assign(by);\n        self.count.wrapping_mul(2)\n    }\n}\nimpl B {\n    fn bump(&mut self, step: u64) -> u64 {\n        self.count.add_assign(step);\n        self.count.wrapping_mul(2)\n    }\n}\n";
        let access = analyze_self_field_access(
            &impl_method(src, "A", "bump"),
            &item_struct(src, "A"),
            &item_struct(src, "B"),
        )
        .unwrap();
        let shape: Vec<(String, bool)> = access
            .fields
            .iter()
            .map(|f| (f.name(), f.mutable))
            .collect();
        assert_eq!(shape, vec![("count".to_owned(), true)]);

        let plan = plan_cross_struct_field_helper(&target(src, "A", "B"), "bump", "bump").unwrap();
        let out = &plan.rewritten;
        assert!(
            out.contains("fn bump_shared(count: &mut u64, by: u64) -> u64 {"),
            "{out}"
        );
        assert!(out.contains("bump_shared(&mut self.count, step)"), "{out}");
    }

    #[test]
    fn field_helper_avoids_name_collisions_and_works_in_inline_modules() {
        let src = "mod inner {\n    struct A { depth: usize, x: u8 }\n    struct B { depth: usize }\n    fn depth() -> usize { 1 }\n    impl A {\n        fn bump(&mut self, by: usize) -> usize {\n            self.depth += by + depth();\n            let r = &self.depth;\n            *r\n        }\n    }\n    impl B {\n        fn bump(&mut self, k: usize) -> usize {\n            self.depth += k + depth();\n            let r = &self.depth;\n            *r\n        }\n    }\n}\n";
        let module = ["inner".to_owned()];
        let t = CrossStructTarget {
            module: &module,
            ..target(src, "A", "B")
        };
        let plan = plan_cross_struct_field_helper(&t, "bump", "bump").unwrap();
        let out = &plan.rewritten;
        assert!(
            out.contains("    fn bump_shared(depth_field: &mut usize, by: usize) -> usize {\n        *depth_field += by + depth();\n        let r = &*depth_field;\n        *r\n    }"),
            "{out}"
        );
        assert!(out.contains("bump_shared(&mut self.depth, k)"), "{out}");
    }

    #[test]
    fn trait_extract_generates_accessors_defaults_impls_and_ufcs_delegation() {
        let plan = plan_cross_struct_trait_extract(
            &target(WALKERS, "WalkerA", "WalkerB"),
            &["qualify", "is_root", "enter"],
        );
        // `enter` mutates two fields: per-field accessors cannot hand out disjoint borrows.
        assert!(plan.unwrap_err().contains("disjoint borrows"));

        let plan = plan_cross_struct_trait_extract(
            &target(WALKERS, "WalkerA", "WalkerB"),
            &["qualify", "is_root"],
        )
        .unwrap();
        let out = &plan.rewritten;
        assert_eq!(plan.generated, "WalkerAWalkerBShared");
        assert!(out.contains("trait WalkerAWalkerBShared {\n    fn prefix(&self) -> &Vec<String>;\n    fn depth(&self) -> &usize;\n"), "{out}");
        assert!(
            out.contains("    fn qualify(&self, name: &str) -> String {\n        let prefix = self.prefix();\n        let depth = self.depth();\n        let mut out = prefix.join(\"::\");"),
            "{out}"
        );
        assert!(out.contains("impl WalkerAWalkerBShared for WalkerA {\n    fn prefix(&self) -> &Vec<String> {\n        &self.prefix\n    }"), "{out}");
        assert!(
            out.contains("impl WalkerAWalkerBShared for WalkerB {"),
            "{out}"
        );
        assert!(
            out.contains("<Self as WalkerAWalkerBShared>::qualify(self, name)"),
            "{out}"
        );
        assert!(
            out.contains("<Self as WalkerAWalkerBShared>::qualify(self, ident)"),
            "{out}"
        );
        assert_eq!(
            out.matches("<Self as WalkerAWalkerBShared>::is_root(self)")
                .count(),
            2,
            "{out}"
        );
        assert!(syn::parse_file(out).is_ok());
    }

    #[test]
    fn trait_extract_uses_unique_accessor_for_single_mutated_field() {
        let src = "struct A { log: Vec<String>, id: u32 }\nstruct B { id: u32, log: Vec<String> }\nimpl A {\n    fn record(&mut self, msg: &str) {\n        self.log.push(msg.to_owned());\n    }\n    fn count(&self) -> usize {\n        self.log.len()\n    }\n}\nimpl B {\n    fn record(&mut self, m: &str) {\n        self.log.push(m.to_owned());\n    }\n    fn count(&self) -> usize {\n        self.log.len()\n    }\n}\n";
        let plan =
            plan_cross_struct_trait_extract(&target(src, "A", "B"), &["record", "count"]).unwrap();
        let out = &plan.rewritten;
        assert!(
            out.contains(
                "    fn log(&self) -> &Vec<String>;\n    fn log_mut(&mut self) -> &mut Vec<String>;"
            ),
            "{out}"
        );
        assert!(
            out.contains("let log = self.log_mut();\n        log.push(msg.to_owned());"),
            "{out}"
        );
        assert!(
            out.contains(
                "fn log_mut(&mut self) -> &mut Vec<String> {\n        &mut self.log\n    }"
            ),
            "{out}"
        );
        assert!(out.contains("<Self as ABShared>::record(self, m)"), "{out}");
    }

    fn helper_err(src: &str) -> String {
        plan_cross_struct_field_helper(&target(src, "A", "B"), "f", "f").unwrap_err()
    }

    fn pair_src(struct_a: &str, struct_b: &str, body: &str, sig: &str) -> String {
        format!(
            "{struct_a}\n{struct_b}\nimpl A {{\n    fn f{sig} {{\n        {body}\n    }}\n    fn g(&self) -> usize {{ 0 }}\n}}\nimpl B {{\n    fn f{sig} {{\n        {body}\n    }}\n    fn g(&self) -> usize {{ 0 }}\n}}\n"
        )
    }

    #[test]
    fn unsafe_shapes_are_rejected_with_reasons() {
        let s = "struct A { n: usize, v: Vec<u8> }";
        let t = "struct B { n: usize, v: Vec<u8> }";
        let cases = [
            (
                pair_src(
                    s,
                    "struct B { n: u32, v: Vec<u8> }",
                    "self.n + 1",
                    "(&self) -> usize",
                ),
                "has type",
            ),
            (
                pair_src(s, t, "self.n + self.g()", "(&self) -> usize"),
                "calls a method on `self`",
            ),
            (
                pair_src(s, t, "let _ = self.n; self", "(&self) -> &Self"),
                "`Self`",
            ),
            (pair_src(s, t, "self.n", "(self) -> usize"), "by value"),
            (
                pair_src(
                    "struct A<T> { n: usize, v: Vec<T> }",
                    "struct B<T> { n: usize, v: Vec<T> }",
                    "self.n",
                    "(&self) -> usize",
                ),
                "generic",
            ),
            (
                pair_src(s, "struct B { v: Vec<u8> }", "self.n", "(&self) -> usize"),
                "missing from struct `B`",
            ),
            (
                pair_src(s, "struct B(usize);", "self.n", "(&self) -> usize"),
                "tuple or unit",
            ),
            (
                pair_src(s, t, "std::mem::size_of_val(self)", "(&self) -> usize"),
                "whole value",
            ),
            (
                pair_src(s, t, "vec![self.n].len()", "(&self) -> usize"),
                "macro",
            ),
            (pair_src(s, t, "1", "(&self) -> usize"), "no `self` fields"),
            (
                pair_src(s, t, "self.v.first()", "(&self) -> Option<&u8>"),
                "may borrow",
            ),
            (
                pair_src(s, t, "let f = || self; f().n", "(&self) -> usize"),
                "whole value",
            ),
        ];
        for (src, needle) in cases {
            let err = helper_err(&src);
            assert!(
                err.contains(needle),
                "expected `{needle}` in `{err}` for\n{src}"
            );
        }

        let five = "struct A { a: u8, b: u8, c: u8, d: u8, e: u8 }";
        let five_b = five.replace("struct A", "struct B");
        let src = pair_src(
            five,
            &five_b,
            "self.a + self.b + self.c + self.d + self.e",
            "(&self) -> u8",
        );
        assert!(helper_err(&src).contains("more than 4"));

        let diverged = pair_src(s, t, "self.n + 1", "(&self) -> usize").replacen(
            "self.n + 1",
            "self.n + 2",
            1,
        );
        assert!(helper_err(&diverged).contains("literals"));

        let elsewhere = format!(
            "mod m {{ pub struct B {{ pub n: usize }} }}\nuse m::B;\n{}",
            pair_src(s, "", "self.n", "(&self) -> usize")
        );
        assert!(helper_err(&elsewhere).contains("not declared in the target module"));

        let same = pair_src(s, t, "self.n", "(&self) -> usize");
        assert!(
            plan_cross_struct_field_helper(&target(&same, "A", "A"), "f", "f")
                .unwrap_err()
                .contains("distinct")
        );
        assert!(
            plan_cross_struct_trait_extract(&target(&same, "A", "B"), &["f"])
                .unwrap_err()
                .contains("two or more")
        );
        let out_of_line = format!(
            "mod child;\n{}",
            pair_src(s, t, "self.n", "(&self) -> usize")
        );
        assert!(
            plan_cross_struct_trait_extract(&target(&out_of_line, "A", "B"), &["f", "g"]).is_err()
        );
    }

    #[test]
    fn trivial_getters_and_direct_delegation_wrappers_are_rejected() {
        let s = "struct A { n: usize, p: Box<usize> }";
        let t = "struct B { n: usize, p: Box<usize> }";
        let helper_def = "fn f_shared(n: &usize) -> usize { *n }\n";
        let cases = [
            (
                pair_src(s, t, "self.n", "(&self) -> usize"),
                "trivial field getter",
            ),
            (
                pair_src(s, t, "*self.p", "(&self) -> usize"),
                "trivial field getter",
            ),
            (
                pair_src(s, t, "&self.n", "(&self) -> &usize"),
                "trivial field getter",
            ),
            (
                format!(
                    "{helper_def}{}",
                    pair_src(s, t, "f_shared(&self.n)", "(&self) -> usize")
                ),
                "direct delegation call",
            ),
            (pair_src(s, t, "self.n + 1", "(&self) -> usize"), "minimum"),
        ];
        for (src, needle) in cases {
            let err = helper_err(&src);
            assert!(
                err.contains(needle),
                "expected `{needle}` in `{err}` for\n{src}"
            );
        }
    }
}
