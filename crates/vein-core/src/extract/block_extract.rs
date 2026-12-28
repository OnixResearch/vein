//! Pure sub-function block auto-extraction.
//!
//! [`crate::blocks`] reports identical inner blocks (`{}`, `for`, `while`, `loop`, `if`,
//! `match`) of two otherwise unrelated functions as [`crate::UnitKind::Block`] matches.
//! [`plan_same_file_block_extraction`] turns such a same-file pair into one private helper
//! `fn <canon>_block_shared(..)` inserted before the canonical function, and replaces both
//! blocks with calls to it.
//!
//! A plan is only produced when a conservative intra-procedural dataflow analysis
//! ([`analyze_block_dataflow`]) proves the rewrite behavior-preserving:
//!
//! - each block is a statement whose value is discarded or unit, and no control flow
//!   escapes it (`return`, `?`, `.await`, `yield`, and `break`/`continue` that leave the
//!   block are rejected; those targeting loops inside the block are kept);
//! - it contains no `unsafe` block, `async` block or closure, macro invocation (whose input
//!   is opaque to the analysis), nested item (including local `static`s), `self`/`Self`,
//!   enclosing generic parameter, enclosing named lifetime, or fn-local item name;
//! - every free variable resolves to exactly one visible binding of the enclosing function
//!   whose type is written down (a simple parameter, `let x: T = ..`, or
//!   `let x = <suffixed literal>`);
//! - each capture is passed as `T` (Copy primitives and shared references, when never
//!   mutated), `&T` (read-only standard containers used only through known `&self`
//!   methods, indexing, or `&x`), or `&mut T` (mutated by assignment, `&mut x`, or a known
//!   mutating method), never moved;
//! - both blocks are strictly alpha-equivalent with their captures as positional
//!   parameters, with matching capture modes and types;
//! - the rewritten file parses.

use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;
use syn::ext::IdentExt;
use syn::visit::Visit;

use super::anti_unify::{
    AntiUnification, LiteralSpanKey, Pos, anti_unify_expr_with_inferred, apply_byte_edits,
    direct_ident, idents_in, is_compound_assign, node_byte_span, node_pos_span, path_ident,
    pos_byte, primitive_type_name,
};
use super::edits::{fn_item_start_byte, line_indent_at_offset};
use super::equivalence::{EquivalenceCheck, attr_name, check_strict_alpha_equivalence};
use super::resolve::{FileImportEnv, file_idents};
use crate::normalize::is_int_type;

/// `(first token start, last token end)` of a syntax node.
type PosSpan = (Pos, Pos);

/// Methods that mutate their receiver (`&mut self`).
const MUTATING_METHODS: &[&str] = &[
    "append",
    "clear",
    "dedup",
    "drain",
    "entry",
    "extend",
    "get_mut",
    "insert",
    "iter_mut",
    "pop",
    "pop_back",
    "pop_front",
    "push",
    "push_back",
    "push_front",
    "push_str",
    "remove",
    "retain",
    "reverse",
    "sort",
    "sort_unstable",
    "truncate",
];

/// Standard-container methods taking `&self` that resolve identically through `&T`.
const READ_METHODS: &[&str] = &[
    "as_bytes",
    "as_slice",
    "as_str",
    "bytes",
    "chars",
    "clone",
    "contains",
    "contains_key",
    "ends_with",
    "first",
    "get",
    "is_empty",
    "iter",
    "keys",
    "last",
    "len",
    "starts_with",
    "to_owned",
    "to_string",
    "to_vec",
    "values",
];

/// Owned standard containers whose `&self` / `&mut self` methods are known.
const STD_OWNED_CONTAINERS: &[&str] = &[
    "BTreeMap",
    "BTreeSet",
    "BinaryHeap",
    "HashMap",
    "HashSet",
    "String",
    "Vec",
    "VecDeque",
];

/// How a captured variable is passed to the extracted helper.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CaptureMode {
    /// `x: T` — a never-mutated Copy primitive or shared reference.
    ByValue,
    /// `x: &T` — a never-mutated, never-moved owned standard container.
    SharedRef,
    /// `x: &mut T` — a mutated variable; uses inside the helper go through `*x`.
    MutRef,
}

/// One free variable of an extracted block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedVar {
    /// Variable name in the analyzed block.
    pub name: String,
    /// Canonical token string of the binding's declared type.
    pub ty: String,
    pub mode: CaptureMode,
    /// Source span of the written type (absent for literal-suffix types).
    ty_span: Option<PosSpan>,
}

impl CapturedVar {
    /// The declared type as written in `src` (falls back to its token string).
    fn ty_text(&self, src: &str) -> String {
        self.ty_span
            .and_then(|(start, end)| {
                let (s, e) = (pos_byte(src, start).ok()?, pos_byte(src, end).ok()?);
                src.get(s..e)
            })
            .map_or_else(|| self.ty.clone(), str::to_owned)
    }

    fn param(&self, src: &str) -> String {
        let ty = self.ty_text(src);
        match self.mode {
            CaptureMode::ByValue => format!("{}: {ty}", self.name),
            CaptureMode::SharedRef => format!("{}: &{ty}", self.name),
            CaptureMode::MutRef => format!("{}: &mut {ty}", self.name),
        }
    }

    fn arg(&self) -> String {
        match self.mode {
            CaptureMode::ByValue => self.name.clone(),
            CaptureMode::SharedRef => format!("&{}", self.name),
            CaptureMode::MutRef => format!("&mut {}", self.name),
        }
    }
}

/// Result of [`analyze_block_dataflow`].
#[derive(Debug, Clone)]
pub struct BlockDataflow {
    /// Captured free variables in first-use order.
    pub captures: Vec<CapturedVar>,
    /// Source rewrites turning the block into the helper body (`x` -> `*x` or `(*x)` for
    /// `&mut` captures depending on enclosing operator precedence, `&x` -> `x` for `&T`
    /// captures).
    rewrites: Vec<(PosSpan, String)>,
}

/// A planned same-file block extraction.
#[derive(Debug, Clone)]
pub struct BlockExtraction {
    pub helper_name: String,
    /// Rendered helper item (inserted before the canonical function).
    pub helper: String,
    /// Call replacing the canonical block.
    pub left_call: String,
    /// Call replacing the duplicate block.
    pub right_call: String,
    /// Captures of the canonical block (the helper's parameters).
    pub captures: Vec<CapturedVar>,
    /// Number of differing literals parameterized onto the helper (0 for exact blocks).
    pub literal_param_count: usize,
    /// `(start_byte, end_byte, replacement)` edits of the file source.
    pub edits: Vec<(usize, usize, String)>,
    /// The file source with `edits` applied (verified to parse).
    pub rewritten: String,
}

// ---------------------------------------------------------------------------
// Block scan: control flow, bindings, and capture use contexts
// ---------------------------------------------------------------------------

/// Syntactic context of one use of a variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UseCtx {
    /// Plain value use (copy or move).
    Value,
    ReadMethod,
    MutMethod,
    OtherMethod,
    IndexBase,
    FieldBase,
    /// Callee expression of a function call `x(args)`.
    CallFunc,
    /// Operand of the postfix `?` operator `x?` (inside a closure).
    TryExpr,
    RefShared,
    RefMut,
    /// Direct left-hand side of `=` or a compound assignment.
    AssignTarget,
    /// Struct literal field shorthand `S { x }`.
    Shorthand,
}

impl UseCtx {
    /// Whether dereferencing a `&mut` capture in this syntactic position requires
    /// parentheses (`(*x)`) because the enclosing postfix operator binds tighter than
    /// prefix `*`.
    fn needs_deref_parens(self) -> bool {
        matches!(
            self,
            Self::ReadMethod
                | Self::MutMethod
                | Self::OtherMethod
                | Self::IndexBase
                | Self::FieldBase
                | Self::CallFunc
                | Self::TryExpr
        )
    }
}

struct Occurrence {
    name: String,
    span: PosSpan,
    ctx: UseCtx,
    in_move_closure: bool,
}

/// Loop/label frame; closures start a fresh frame.
#[derive(Default)]
struct JumpFrame {
    loops: usize,
    labels: Vec<String>,
}

struct BlockScan {
    violation: Option<String>,
    frames: Vec<JumpFrame>,
    closure_depth: usize,
    move_depth: usize,
    labels: BTreeSet<String>,
    lifetimes: BTreeSet<String>,
    bound: BTreeSet<String>,
    occurrences: Vec<Occurrence>,
    ctx: BTreeMap<Pos, UseCtx>,
    ref_spans: BTreeMap<Pos, PosSpan>,
    /// Roots of assignment targets and `&mut` borrows.
    assigned: BTreeSet<String>,
    /// Receivers (roots) of known mutating method calls.
    method_mutated: BTreeSet<String>,
}

impl Default for BlockScan {
    fn default() -> Self {
        Self {
            violation: None,
            frames: vec![JumpFrame::default()],
            closure_depth: 0,
            move_depth: 0,
            labels: BTreeSet::new(),
            lifetimes: BTreeSet::new(),
            bound: BTreeSet::new(),
            occurrences: Vec::new(),
            ctx: BTreeMap::new(),
            ref_spans: BTreeMap::new(),
            assigned: BTreeSet::new(),
            method_mutated: BTreeSet::new(),
        }
    }
}

fn ident_pos(ident: &syn::Ident) -> Pos {
    let lc = ident.span().start();
    (lc.line, lc.column)
}

/// Root variable of a place expression (`x`, `x.f`, `x[i]`, `*x`, `(x)`).
fn place_root(expr: &syn::Expr) -> Option<String> {
    match expr {
        syn::Expr::Path(_) => direct_ident(expr).map(|id| id.unraw().to_string()),
        syn::Expr::Paren(p) => place_root(&p.expr),
        syn::Expr::Group(g) => place_root(&g.expr),
        syn::Expr::Field(f) => place_root(&f.base),
        syn::Expr::Index(i) => place_root(&i.expr),
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => place_root(&u.expr),
        _ => None,
    }
}

impl BlockScan {
    fn reject(&mut self, reason: String) {
        self.violation.get_or_insert(reason);
    }

    fn mark(&mut self, expr: &syn::Expr, ctx: UseCtx) {
        if let Some(id) = direct_ident(expr) {
            self.ctx.insert(ident_pos(id), ctx);
        }
    }

    fn frame(&mut self) -> &mut JumpFrame {
        if self.frames.is_empty() {
            self.frames.push(JumpFrame::default());
        }
        let last = self.frames.len() - 1;
        &mut self.frames[last]
    }

    fn check_jump(&mut self, label: Option<&syn::Lifetime>, what: &str) {
        let frame = self.frame();
        let escapes = match label {
            Some(l) => !frame.labels.contains(&l.ident.to_string()),
            None => frame.loops == 0,
        };
        if escapes {
            self.reject(format!("block contains a `{what}` that leaves the block"));
        }
    }

    fn in_loop(&mut self, label: Option<&syn::Label>, f: impl FnOnce(&mut Self)) {
        let frame = self.frame();
        frame.loops += 1;
        if let Some(l) = label {
            frame.labels.push(l.name.ident.to_string());
        }
        f(self);
        let frame = self.frame();
        frame.loops -= 1;
        if label.is_some() {
            frame.labels.pop();
        }
    }
}

impl<'ast> Visit<'ast> for BlockScan {
    fn visit_expr(&mut self, node: &'ast syn::Expr) {
        if self.violation.is_some() {
            return;
        }
        let bad = match node {
            syn::Expr::Await(_) => Some("`.await`"),
            syn::Expr::Yield(_) => Some("`yield`"),
            syn::Expr::Async(_) => Some("an `async` block"),
            syn::Expr::Unsafe(_) => Some("an `unsafe` block"),
            syn::Expr::TryBlock(_) => Some("a `try` block"),
            syn::Expr::Verbatim(_) => Some("unparsed syntax"),
            _ => None,
        };
        if let Some(bad) = bad {
            self.reject(format!("block contains {bad}"));
            return;
        }
        syn::visit::visit_expr(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if let Some(id) = path_ident(node) {
            let pos = ident_pos(id);
            let end = id.span().end();
            self.occurrences.push(Occurrence {
                name: id.unraw().to_string(),
                span: (pos, (end.line, end.column)),
                ctx: self.ctx.get(&pos).copied().unwrap_or(UseCtx::Value),
                in_move_closure: self.move_depth > 0,
            });
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        let method = node.method.unraw().to_string();
        let ctx = if READ_METHODS.contains(&method.as_str()) {
            UseCtx::ReadMethod
        } else if MUTATING_METHODS.contains(&method.as_str()) {
            if let Some(root) = place_root(&node.receiver) {
                self.method_mutated.insert(root);
            }
            UseCtx::MutMethod
        } else {
            UseCtx::OtherMethod
        };
        self.mark(&node.receiver, ctx);
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_expr_index(&mut self, node: &'ast syn::ExprIndex) {
        self.mark(&node.expr, UseCtx::IndexBase);
        syn::visit::visit_expr_index(self, node);
    }

    fn visit_expr_field(&mut self, node: &'ast syn::ExprField) {
        self.mark(&node.base, UseCtx::FieldBase);
        syn::visit::visit_expr_field(self, node);
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        self.mark(&node.func, UseCtx::CallFunc);
        syn::visit::visit_expr_call(self, node);
    }

    fn visit_expr_reference(&mut self, node: &'ast syn::ExprReference) {
        if node.mutability.is_some() {
            self.mark(&node.expr, UseCtx::RefMut);
            if let Some(root) = place_root(&node.expr) {
                self.assigned.insert(root);
            }
        } else if let Some(id) = direct_ident(&node.expr) {
            let pos = ident_pos(id);
            self.ctx.insert(pos, UseCtx::RefShared);
            if let Some(span) = node_pos_span(node) {
                self.ref_spans.insert(pos, span);
            }
        }
        syn::visit::visit_expr_reference(self, node);
    }

    fn visit_expr_assign(&mut self, node: &'ast syn::ExprAssign) {
        self.mark(&node.left, UseCtx::AssignTarget);
        if let Some(root) = place_root(&node.left) {
            self.assigned.insert(root);
        }
        syn::visit::visit_expr_assign(self, node);
    }

    fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
        if is_compound_assign(&node.op) {
            self.mark(&node.left, UseCtx::AssignTarget);
            if let Some(root) = place_root(&node.left) {
                self.assigned.insert(root);
            }
        }
        syn::visit::visit_expr_binary(self, node);
    }

    fn visit_expr_struct(&mut self, node: &'ast syn::ExprStruct) {
        for field in &node.fields {
            if field.colon_token.is_none() && matches!(field.member, syn::Member::Named(_)) {
                self.mark(&field.expr, UseCtx::Shorthand);
            }
        }
        syn::visit::visit_expr_struct(self, node);
    }

    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        self.bound.insert(node.ident.unraw().to_string());
        syn::visit::visit_pat_ident(self, node);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        if node.asyncness.is_some() {
            self.reject("block contains an `async` closure".to_owned());
            return;
        }
        let moves = node.capture.is_some();
        self.frames.push(JumpFrame::default());
        self.closure_depth += 1;
        if moves {
            self.move_depth += 1;
        }
        syn::visit::visit_expr_closure(self, node);
        if moves {
            self.move_depth -= 1;
        }
        self.closure_depth -= 1;
        self.frames.pop();
    }

    fn visit_expr_return(&mut self, node: &'ast syn::ExprReturn) {
        if self.closure_depth == 0 {
            self.reject("block contains a `return`".to_owned());
        }
        syn::visit::visit_expr_return(self, node);
    }

    fn visit_expr_try(&mut self, node: &'ast syn::ExprTry) {
        if self.closure_depth == 0 {
            self.reject("block contains a `?` early exit".to_owned());
        }
        self.mark(&node.expr, UseCtx::TryExpr);
        syn::visit::visit_expr_try(self, node);
    }

    fn visit_expr_break(&mut self, node: &'ast syn::ExprBreak) {
        self.check_jump(node.label.as_ref(), "break");
        syn::visit::visit_expr_break(self, node);
    }

    fn visit_expr_continue(&mut self, node: &'ast syn::ExprContinue) {
        self.check_jump(node.label.as_ref(), "continue");
        syn::visit::visit_expr_continue(self, node);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        if let Some(label) = &node.label {
            self.visit_label(label);
        }
        self.visit_pat(&node.pat);
        // The iterator is evaluated outside the loop.
        self.visit_expr(&node.expr);
        self.in_loop(node.label.as_ref(), |s| s.visit_block(&node.body));
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.in_loop(node.label.as_ref(), |s| {
            syn::visit::visit_expr_while(s, node)
        });
    }

    fn visit_expr_loop(&mut self, node: &'ast syn::ExprLoop) {
        self.in_loop(node.label.as_ref(), |s| {
            syn::visit::visit_expr_loop(s, node)
        });
    }

    fn visit_expr_block(&mut self, node: &'ast syn::ExprBlock) {
        match &node.label {
            Some(label) => {
                self.frame().labels.push(label.name.ident.to_string());
                syn::visit::visit_expr_block(self, node);
                self.frame().labels.pop();
            }
            None => syn::visit::visit_expr_block(self, node),
        }
    }

    fn visit_label(&mut self, node: &'ast syn::Label) {
        self.labels.insert(node.name.ident.to_string());
        syn::visit::visit_label(self, node);
    }

    fn visit_lifetime(&mut self, node: &'ast syn::Lifetime) {
        self.lifetimes.insert(node.ident.to_string());
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        let name = node
            .path
            .segments
            .last()
            .map_or_else(String::new, |s| s.ident.to_string());
        self.reject(format!(
            "block invokes macro `{name}!`, whose input is opaque to dataflow analysis"
        ));
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {
        self.reject("block declares a nested item (fn, `static`, type, ...)".to_owned());
    }
}

// ---------------------------------------------------------------------------
// Enclosing-function bindings
// ---------------------------------------------------------------------------

/// Declared type of a binding and how it may be captured.
#[derive(Debug, Clone)]
struct BindingType {
    canon: String,
    span: Option<PosSpan>,
    kind: TypeKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TypeKind {
    Copy,
    OwnedStd,
    Unsupported(String),
}

#[derive(Debug, Clone)]
struct Binding {
    name: String,
    /// Position from which the binding is in scope.
    visible_from: Pos,
    /// Region containing every use the binding may resolve.
    scope: PosSpan,
    ty: Option<BindingType>,
}

const WHOLE_FN: PosSpan = ((0, 0), (usize::MAX, usize::MAX));

/// Shape-only classification of a capture type.
fn classify_type(ty: &syn::Type, forbidden: &BTreeSet<String>) -> TypeKind {
    #[derive(Default)]
    struct TypeScan {
        bad: Option<String>,
    }
    impl<'ast> Visit<'ast> for TypeScan {
        fn visit_type(&mut self, node: &'ast syn::Type) {
            let bad = match node {
                syn::Type::ImplTrait(_) => Some("`impl Trait`"),
                syn::Type::Infer(_) => Some("`_`"),
                syn::Type::Macro(_) => Some("a type macro"),
                syn::Type::Verbatim(_) => Some("unparsed type syntax"),
                syn::Type::Reference(r) if r.mutability.is_some() => Some("a `&mut` reference"),
                _ => None,
            };
            if let Some(bad) = bad {
                self.bad.get_or_insert_with(|| bad.to_owned());
            }
            syn::visit::visit_type(self, node);
        }

        fn visit_lifetime(&mut self, node: &'ast syn::Lifetime) {
            if node.ident != "static" && node.ident != "_" {
                self.bad
                    .get_or_insert_with(|| format!("named lifetime `'{}`", node.ident));
            }
        }
    }

    let mut scan = TypeScan::default();
    scan.visit_type(ty);
    let mut idents = BTreeSet::new();
    idents_in(ty.to_token_stream(), &mut idents);
    if let Some(bad) = idents
        .iter()
        .find(|i| *i == "Self" || forbidden.contains(*i))
    {
        scan.bad
            .get_or_insert_with(|| format!("generic or `Self` type `{bad}`"));
    }
    if let Some(bad) = scan.bad {
        return TypeKind::Unsupported(bad);
    }
    let mut inner = ty;
    while let syn::Type::Paren(syn::TypeParen { elem, .. })
    | syn::Type::Group(syn::TypeGroup { elem, .. }) = inner
    {
        inner = elem;
    }
    if primitive_type_name(inner).is_some() || matches!(inner, syn::Type::Reference(_)) {
        return TypeKind::Copy;
    }
    if let syn::Type::Path(p) = inner
        && p.qself.is_none()
        && let Some(last) = p.path.segments.last()
        && STD_OWNED_CONTAINERS.contains(&last.ident.to_string().as_str())
    {
        return TypeKind::OwnedStd;
    }
    TypeKind::Unsupported(format!(
        "type `{}` has unknown copy/move semantics",
        ty.to_token_stream()
    ))
}

/// Description of the first non-`'static` reference or `'_` lifetime in a capture type.
///
/// Behind `&mut`, such a borrow is invariant: the helper's elided parameter lifetimes are
/// independent, so writes like `*cur = other` or `(*buf).push(item)` fail to borrow-check.
fn non_static_borrow(canon: &str) -> Result<Option<String>, String> {
    #[derive(Default)]
    struct BorrowScan {
        found: Option<String>,
    }
    impl<'ast> Visit<'ast> for BorrowScan {
        fn visit_type_reference(&mut self, node: &'ast syn::TypeReference) {
            if node.lifetime.as_ref().is_none_or(|l| l.ident != "static") {
                self.found.get_or_insert_with(|| {
                    format!("the non-`'static` reference `{}`", node.to_token_stream())
                });
            }
            syn::visit::visit_type_reference(self, node);
        }

        fn visit_lifetime(&mut self, node: &'ast syn::Lifetime) {
            if node.ident == "_" {
                self.found
                    .get_or_insert_with(|| "an elided `'_` lifetime".to_owned());
            }
        }
    }

    let ty: syn::Type = syn::parse_str(canon)
        .map_err(|e| format!("capture type `{canon}` does not reparse: {e}"))?;
    let mut scan = BorrowScan::default();
    scan.visit_type(&ty);
    Ok(scan.found)
}

/// Type of a literal initializer whose type is fully determined by the literal itself.
fn literal_type(expr: &syn::Expr) -> Option<String> {
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) if !i.suffix().is_empty() => Some(i.suffix().to_owned()),
            syn::Lit::Float(f) if matches!(f.suffix(), "f32" | "f64") => {
                Some(f.suffix().to_owned())
            }
            syn::Lit::Bool(_) => Some("bool".to_owned()),
            syn::Lit::Char(_) => Some("char".to_owned()),
            syn::Lit::Byte(_) => Some("u8".to_owned()),
            syn::Lit::Str(s) if s.suffix().is_empty() => Some("&'static str".to_owned()),
            _ => None,
        },
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => literal_type(&u.expr),
        syn::Expr::Paren(p) => literal_type(&p.expr),
        _ => None,
    }
}

/// Primitive numeric methods that preserve the receiver's primitive scalar type.
const PRIM_SELF_METHODS: &[&str] = &[
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "saturating_add",
    "saturating_sub",
    "saturating_mul",
    "min",
    "max",
];

fn is_float_prim(ty: &str) -> bool {
    matches!(ty, "f32" | "f64")
}

fn is_numeric_prim(ty: &str) -> bool {
    is_int_type(ty) || is_float_prim(ty)
}

fn is_unsuffixed_int_lit(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(l) => matches!(&l.lit, syn::Lit::Int(i) if i.suffix().is_empty()),
        syn::Expr::Paren(p) => is_unsuffixed_int_lit(&p.expr),
        syn::Expr::Group(g) => is_unsuffixed_int_lit(&g.expr),
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => is_unsuffixed_int_lit(&u.expr),
        _ => false,
    }
}

fn is_nonneg_unsuffixed_int_lit(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(l) => matches!(&l.lit, syn::Lit::Int(i) if i.suffix().is_empty()),
        syn::Expr::Paren(p) => is_nonneg_unsuffixed_int_lit(&p.expr),
        syn::Expr::Group(g) => is_nonneg_unsuffixed_int_lit(&g.expr),
        _ => false,
    }
}

fn is_unsuffixed_float_lit(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(l) => matches!(&l.lit, syn::Lit::Float(f) if f.suffix().is_empty()),
        syn::Expr::Paren(p) => is_unsuffixed_float_lit(&p.expr),
        syn::Expr::Group(g) => is_unsuffixed_float_lit(&g.expr),
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => {
            is_unsuffixed_float_lit(&u.expr)
        }
        _ => false,
    }
}

/// If `canon` is a shared reference to a slice (`&[T]`, `&'static [T]`, `&&[T]`), return `T`.
fn slice_elem_type(canon: &str) -> Option<syn::Type> {
    let ty: syn::Type = syn::parse_str(canon).ok()?;
    let mut inner = &ty;
    let mut saw_ref = false;
    loop {
        match inner {
            syn::Type::Paren(p) => inner = &p.elem,
            syn::Type::Group(g) => inner = &g.elem,
            syn::Type::Reference(r) if r.mutability.is_none() => {
                saw_ref = true;
                inner = &r.elem;
            }
            _ => break,
        }
    }
    if !saw_ref {
        return None;
    }
    match inner {
        syn::Type::Slice(s) => Some((*s.elem).clone()),
        _ => None,
    }
}

/// If `canon` is `Vec<T>` (or a shared reference `&Vec<T>`, optionally `std::vec::Vec<T>` /
/// `alloc::vec::Vec<T>`), return `T`.
fn vec_elem_type(canon: &str) -> Option<syn::Type> {
    let ty: syn::Type = syn::parse_str(canon).ok()?;
    let mut inner = &ty;
    loop {
        match inner {
            syn::Type::Paren(p) => inner = &p.elem,
            syn::Type::Group(g) => inner = &g.elem,
            syn::Type::Reference(r) if r.mutability.is_none() => inner = &r.elem,
            _ => break,
        }
    }
    let syn::Type::Path(p) = inner else {
        return None;
    };
    if p.qself.is_some() {
        return None;
    }
    let segs: Vec<&syn::PathSegment> = p.path.segments.iter().collect();
    let last = *segs.last()?;
    if last.ident != "Vec" {
        return None;
    }
    if segs.len() == 1 {
        if p.path.leading_colon.is_some() {
            return None;
        }
    } else {
        let valid_prefix = segs.len() == 3
            && matches!(segs[0].ident.to_string().as_str(), "std" | "alloc")
            && segs[1].ident == "vec";
        if !valid_prefix {
            return None;
        }
    }
    let syn::PathArguments::AngleBracketed(ab) = &last.arguments else {
        return None;
    };
    if ab.args.len() != 1 {
        return None;
    }
    match ab.args.first()? {
        syn::GenericArgument::Type(elem) => Some(elem.clone()),
        _ => None,
    }
}

fn is_str_or_string_canon(canon: &str) -> bool {
    matches!(
        canon,
        "String"
            | "& String"
            | "& 'static String"
            | "& str"
            | "& 'static str"
            | "&str"
            | "&'static str"
    )
}

fn is_len_container_canon(canon: &str, kind: &TypeKind) -> bool {
    *kind == TypeKind::OwnedStd
        || is_str_or_string_canon(canon)
        || slice_elem_type(canon).is_some()
        || vec_elem_type(canon).is_some()
}

fn copy_prim_binding(canon: String) -> BindingType {
    BindingType {
        canon,
        span: None,
        kind: TypeKind::Copy,
    }
}

/// Every binding of the enclosing function outside the target block.
struct OuterBindings<'t> {
    target: &'t syn::Expr,
    forbidden: &'t BTreeSet<String>,
    regions: Vec<PosSpan>,
    pending_from: Option<Pos>,
    typed_sites: BTreeMap<Pos, BindingType>,
    bindings: Vec<Binding>,
}

impl OuterBindings<'_> {
    fn region(&mut self, span: Option<PosSpan>, f: impl FnOnce(&mut Self)) {
        match span {
            Some(span) => {
                self.regions.push(span);
                f(self);
                self.regions.pop();
            }
            None => f(self),
        }
    }

    /// Visit a `let` / `if let` pattern whose bindings are only visible after `node`.
    fn pattern_after(&mut self, pat: &syn::Pat, after: Option<PosSpan>) {
        self.pending_from = after.map(|(_, end)| end);
        self.visit_pat(pat);
        self.pending_from = None;
    }

    /// Innermost binding named `name` visible at `at`, if any.
    fn active_binding(&self, name: &str, at: Pos) -> Option<&Binding> {
        self.bindings
            .iter()
            .rev()
            .find(|b| b.name == name && contains(b.scope, (at, at)) && b.visible_from <= at)
    }

    /// Conservatively infer the exact type of an untyped `let` initializer from literals,
    /// primitive casts, already-known visible bindings, primitive arithmetic, and explicit
    /// stdlib constructors.
    fn infer_expr_type(&self, expr: &syn::Expr, at: Pos) -> Option<BindingType> {
        if let Some(canon) = literal_type(expr) {
            return Some(copy_prim_binding(canon));
        }
        match expr {
            syn::Expr::Paren(p) => self.infer_expr_type(&p.expr, at),
            syn::Expr::Group(g) => self.infer_expr_type(&g.expr, at),
            syn::Expr::Unary(u) => {
                let inner = self.infer_expr_type(&u.expr, at)?;
                match u.op {
                    syn::UnOp::Neg(_) if is_numeric_prim(&inner.canon) => Some(inner),
                    syn::UnOp::Not(_)
                        if inner.canon == "bool" || is_int_type(&inner.canon) =>
                    {
                        Some(inner)
                    }
                    _ => None,
                }
            }
            syn::Expr::Cast(c) => primitive_type_name(&c.ty).map(copy_prim_binding),
            syn::Expr::Path(_) => {
                let name = direct_ident(expr)?.unraw().to_string();
                let bt = self.active_binding(&name, at)?.ty.as_ref()?;
                matches!(bt.kind, TypeKind::Copy | TypeKind::OwnedStd).then(|| bt.clone())
            }
            syn::Expr::Index(idx) => {
                let index_is_usize = is_nonneg_unsuffixed_int_lit(&idx.index)
                    || self
                        .infer_expr_type(&idx.index, at)
                        .is_some_and(|t| t.canon == "usize");
                if !index_is_usize {
                    return None;
                }
                let base = self.infer_expr_type(&idx.expr, at)?;
                let elem = slice_elem_type(&base.canon).or_else(|| vec_elem_type(&base.canon))?;
                let kind = classify_type(&elem, self.forbidden);
                matches!(kind, TypeKind::Copy | TypeKind::OwnedStd).then(|| BindingType {
                    canon: elem.to_token_stream().to_string(),
                    span: None,
                    kind,
                })
            }
            syn::Expr::Binary(b) => {
                use syn::BinOp as O;
                match b.op {
                    O::Eq(_)
                    | O::Ne(_)
                    | O::Lt(_)
                    | O::Le(_)
                    | O::Gt(_)
                    | O::Ge(_)
                    | O::And(_)
                    | O::Or(_) => Some(copy_prim_binding("bool".to_owned())),
                    O::Shl(_) | O::Shr(_) => {
                        let lhs = self.infer_expr_type(&b.left, at)?;
                        is_int_type(&lhs.canon).then_some(lhs)
                    }
                    O::Add(_)
                    | O::Sub(_)
                    | O::Mul(_)
                    | O::Div(_)
                    | O::Rem(_)
                    | O::BitAnd(_)
                    | O::BitOr(_)
                    | O::BitXor(_) => {
                        let lhs = self.infer_expr_type(&b.left, at);
                        let rhs = self.infer_expr_type(&b.right, at);
                        match (lhs, rhs) {
                            (Some(l), Some(r))
                                if l.canon == r.canon && is_numeric_prim(&l.canon) =>
                            {
                                Some(l)
                            }
                            (Some(t), None)
                                if (is_int_type(&t.canon) && is_unsuffixed_int_lit(&b.right))
                                    || (is_float_prim(&t.canon)
                                        && is_unsuffixed_float_lit(&b.right)) =>
                            {
                                Some(t)
                            }
                            (None, Some(t))
                                if (is_int_type(&t.canon) && is_unsuffixed_int_lit(&b.left))
                                    || (is_float_prim(&t.canon)
                                        && is_unsuffixed_float_lit(&b.left)) =>
                            {
                                Some(t)
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            syn::Expr::Call(call) => self.infer_std_ctor_type(call),
            syn::Expr::MethodCall(mc) if mc.turbofish.is_none() => {
                let method = mc.method.unraw().to_string();
                let recv = self.infer_expr_type(&mc.receiver, at)?;
                if mc.args.is_empty() {
                    match method.as_str() {
                        "len" if is_len_container_canon(&recv.canon, &recv.kind) => {
                            Some(copy_prim_binding("usize".to_owned()))
                        }
                        "is_empty" if is_len_container_canon(&recv.canon, &recv.kind) => {
                            Some(copy_prim_binding("bool".to_owned()))
                        }
                        "as_bytes" if is_str_or_string_canon(&recv.canon) => {
                            Some(copy_prim_binding("& [u8]".to_owned()))
                        }
                        "as_slice" => {
                            let elem = vec_elem_type(&recv.canon)?;
                            let slice_ty = syn::Type::Reference(syn::TypeReference {
                                and_token: Default::default(),
                                lifetime: None,
                                mutability: None,
                                elem: Box::new(syn::Type::Slice(syn::TypeSlice {
                                    bracket_token: Default::default(),
                                    elem: Box::new(elem),
                                })),
                            });
                            let kind = classify_type(&slice_ty, self.forbidden);
                            (kind == TypeKind::Copy).then(|| BindingType {
                                canon: slice_ty.to_token_stream().to_string(),
                                span: None,
                                kind,
                            })
                        }
                        "to_owned" | "to_string"
                            if is_str_or_string_canon(&recv.canon)
                                || is_numeric_prim(&recv.canon)
                                || matches!(recv.canon.as_str(), "bool" | "char") =>
                        {
                            Some(BindingType {
                                canon: "String".to_owned(),
                                span: None,
                                kind: TypeKind::OwnedStd,
                            })
                        }
                        _ => None,
                    }
                } else if mc.args.len() == 1
                    && PRIM_SELF_METHODS.contains(&method.as_str())
                    && is_numeric_prim(&recv.canon)
                {
                    Some(recv)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Infer `String` or an explicitly turbofished std owned container (`Vec::<u64>::new()`).
    fn infer_std_ctor_type(&self, call: &syn::ExprCall) -> Option<BindingType> {
        let syn::Expr::Path(ep) = call.func.as_ref() else {
            return None;
        };
        if ep.qself.is_some() || ep.path.segments.len() < 2 {
            return None;
        }
        let segs: Vec<&syn::PathSegment> = ep.path.segments.iter().collect();
        let method = segs.last()?.ident.unraw().to_string();
        if !matches!(method.as_str(), "new" | "with_capacity" | "from") {
            return None;
        }
        let ty_seg = segs[segs.len() - 2];
        let ty_name = ty_seg.ident.unraw().to_string();
        if !STD_OWNED_CONTAINERS.contains(&ty_name.as_str()) {
            return None;
        }
        // Only allow bare `Container::ctor` or `std`/`core`/`alloc` qualified paths.
        if segs.len() > 2
            && !matches!(
                segs[0].ident.unraw().to_string().as_str(),
                "std" | "core" | "alloc"
            )
        {
            return None;
        }
        if ty_name == "String" && matches!(ty_seg.arguments, syn::PathArguments::None) {
            return Some(BindingType {
                canon: "String".to_owned(),
                span: None,
                kind: TypeKind::OwnedStd,
            });
        }
        // Generic containers require explicit turbofish type arguments (`Vec::<u64>::new()`).
        let syn::PathArguments::AngleBracketed(ab) = &ty_seg.arguments else {
            return None;
        };
        let mut clean_ab = ab.clone();
        clean_ab.colon2_token = None;
        let ty_str = format!("{ty_name}{}", clean_ab.to_token_stream());
        let parsed_ty: syn::Type = syn::parse_str(&ty_str).ok()?;
        let kind = classify_type(&parsed_ty, self.forbidden);
        (kind == TypeKind::OwnedStd).then(|| BindingType {
            canon: parsed_ty.to_token_stream().to_string(),
            span: None,
            kind,
        })
    }
}

impl<'ast> Visit<'ast> for OuterBindings<'_> {
    fn visit_expr(&mut self, node: &'ast syn::Expr) {
        if std::ptr::eq(node, self.target) {
            return;
        }
        syn::visit::visit_expr(self, node);
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.region(node_pos_span(node), |s| syn::visit::visit_block(s, node));
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        self.region(node_pos_span(node), |s| syn::visit::visit_arm(s, node));
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        self.region(node_pos_span(node), |s| syn::visit::visit_expr_if(s, node));
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.region(node_pos_span(node), |s| {
            syn::visit::visit_expr_while(s, node)
        });
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.region(node_pos_span(&node.body), |s| s.visit_pat(&node.pat));
        self.visit_expr(&node.expr);
        self.visit_block(&node.body);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.region(node_pos_span(&node.body), |s| {
            for input in &node.inputs {
                s.visit_pat(input);
            }
        });
        self.visit_expr(&node.body);
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        let typed = match &node.pat {
            syn::Pat::Type(pt) => match pt.pat.as_ref() {
                syn::Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => Some((
                    ident_pos(&pi.ident),
                    BindingType {
                        canon: pt.ty.to_token_stream().to_string(),
                        span: node_pos_span(&*pt.ty),
                        kind: classify_type(&pt.ty, self.forbidden),
                    },
                )),
                _ => None,
            },
            syn::Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => node
                .init
                .as_ref()
                .filter(|init| init.diverge.is_none())
                .and_then(|init| {
                    let at = node_pos_span(node).map_or_else(|| ident_pos(&pi.ident), |(s, _)| s);
                    self.infer_expr_type(&init.expr, at)
                })
                .map(|bt| (ident_pos(&pi.ident), bt)),
            _ => None,
        };
        if let Some((pos, ty)) = typed {
            self.typed_sites.insert(pos, ty);
        }
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.pattern_after(&node.pat, node_pos_span(node));
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        self.visit_expr(&node.expr);
        self.pattern_after(&node.pat, node_pos_span(node));
    }

    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        let pos = ident_pos(&node.ident);
        let scope = self.regions.last().copied().unwrap_or(WHOLE_FN);
        self.bindings.push(Binding {
            name: node.ident.unraw().to_string(),
            visible_from: self.pending_from.unwrap_or(pos),
            scope,
            ty: self.typed_sites.get(&pos).cloned(),
        });
        syn::visit::visit_pat_ident(self, node);
    }
}

/// Names of items declared anywhere inside `block` (fn-local items and `use` leaves).
fn nested_item_names(block: &syn::Block) -> BTreeSet<String> {
    #[derive(Default)]
    struct Items {
        names: BTreeSet<String>,
    }
    fn use_leaves(tree: &syn::UseTree, out: &mut BTreeSet<String>) {
        match tree {
            syn::UseTree::Path(p) => use_leaves(&p.tree, out),
            syn::UseTree::Name(n) => {
                out.insert(n.ident.unraw().to_string());
            }
            syn::UseTree::Rename(r) => {
                out.insert(r.rename.unraw().to_string());
            }
            syn::UseTree::Group(g) => g.items.iter().for_each(|t| use_leaves(t, out)),
            syn::UseTree::Glob(_) => {
                out.insert("*".to_owned());
            }
        }
    }
    impl<'ast> Visit<'ast> for Items {
        fn visit_item(&mut self, node: &'ast syn::Item) {
            let ident = match node {
                syn::Item::Fn(i) => Some(&i.sig.ident),
                syn::Item::Const(i) => Some(&i.ident),
                syn::Item::Static(i) => Some(&i.ident),
                syn::Item::Struct(i) => Some(&i.ident),
                syn::Item::Enum(i) => Some(&i.ident),
                syn::Item::Union(i) => Some(&i.ident),
                syn::Item::Type(i) => Some(&i.ident),
                syn::Item::Trait(i) => Some(&i.ident),
                syn::Item::Mod(i) => Some(&i.ident),
                syn::Item::Macro(i) => i.ident.as_ref(),
                syn::Item::Use(u) => {
                    use_leaves(&u.tree, &mut self.names);
                    None
                }
                _ => None,
            };
            if let Some(ident) = ident {
                self.names.insert(ident.unraw().to_string());
            }
        }
    }
    let mut items = Items::default();
    items.visit_block(block);
    items.names
}

fn contains(outer: PosSpan, inner: PosSpan) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}

/// Analyze the free variables of `block_expr`, an expression inside `enclosing`'s body.
///
/// Returns the captures in first-use order with their declared types and capture modes,
/// or why the block cannot be extracted safely (escaping control flow, `unsafe`/`async`,
/// macros, nested items, `self`, generic or fn-local names, untyped or ambiguous free
/// variables, moved or unknown uses of owned values, `&mut` captures in `move` closures).
pub fn analyze_block_dataflow(
    enclosing: &syn::ItemFn,
    block_expr: &syn::Expr,
) -> Result<BlockDataflow, String> {
    let block_span = node_pos_span(block_expr).ok_or_else(|| "block has no tokens".to_owned())?;

    let mut scan = BlockScan::default();
    scan.visit_expr(block_expr);
    if let Some(v) = scan.violation {
        return Err(v);
    }
    let mut idents = BTreeSet::new();
    idents_in(block_expr.to_token_stream(), &mut idents);
    if idents.contains("self") || idents.contains("Self") {
        return Err("block refers to `self`/`Self`".to_owned());
    }
    let generics: BTreeSet<String> = enclosing
        .sig
        .generics
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Type(t) => Some(t.ident.unraw().to_string()),
            syn::GenericParam::Const(c) => Some(c.ident.unraw().to_string()),
            syn::GenericParam::Lifetime(_) => None,
        })
        .collect();
    if let Some(g) = idents.intersection(&generics).next() {
        return Err(format!(
            "block mentions generic parameter `{g}` of `{}`",
            enclosing.sig.ident
        ));
    }
    let local_items = nested_item_names(&enclosing.block);
    if local_items.contains("*") {
        return Err("enclosing function has a fn-local glob import".to_owned());
    }
    if let Some(item) = idents.intersection(&local_items).next() {
        return Err(format!(
            "block refers to fn-local item `{item}`, which the helper cannot see"
        ));
    }

    if let Some(lt) = scan
        .lifetimes
        .iter()
        .find(|lt| !scan.labels.contains(*lt) && *lt != "static" && *lt != "_")
    {
        return Err(format!(
            "block mentions lifetime `'{lt}` of the enclosing function"
        ));
    }

    let mut outer = OuterBindings {
        target: block_expr,
        forbidden: &generics,
        regions: Vec::new(),
        pending_from: None,
        typed_sites: BTreeMap::new(),
        bindings: Vec::new(),
    };
    for input in &enclosing.sig.inputs {
        let syn::FnArg::Typed(pt) = input else {
            return Err("enclosing function takes a `self` receiver".to_owned());
        };
        if let syn::Pat::Ident(pi) = pt.pat.as_ref()
            && pi.by_ref.is_none()
            && pi.subpat.is_none()
        {
            outer.typed_sites.insert(
                ident_pos(&pi.ident),
                BindingType {
                    canon: pt.ty.to_token_stream().to_string(),
                    span: node_pos_span(&*pt.ty),
                    kind: classify_type(&pt.ty, &generics),
                },
            );
        }
        outer.pending_from = Some((0, 0));
        outer.visit_pat(&pt.pat);
        outer.pending_from = None;
    }
    outer.visit_block(&enclosing.block);
    let bindings = outer.bindings;

    // Resolve each free name to its single visible binding, in first-use order.
    let mut captures: Vec<(CapturedVar, TypeKind)> = Vec::new();
    for occ in &scan.occurrences {
        if captures.iter().any(|(c, _)| c.name == occ.name) {
            continue;
        }
        let visible: Vec<&Binding> = bindings
            .iter()
            .filter(|b| {
                b.name == occ.name
                    && contains(b.scope, block_span)
                    && b.visible_from <= block_span.0
            })
            .collect();
        if scan.bound.contains(&occ.name) {
            if visible.is_empty() {
                continue;
            }
            return Err(format!(
                "`{}` is bound inside the block while also visible from the enclosing function",
                occ.name
            ));
        }
        let binding = match visible.as_slice() {
            [] => continue,
            [one] => *one,
            _ => {
                return Err(format!(
                    "free variable `{}` has several shadowing bindings in the enclosing function",
                    occ.name
                ));
            }
        };
        let ty = binding.ty.clone().ok_or_else(|| {
            format!(
                "type of free variable `{}` cannot be proven from the enclosing function",
                occ.name
            )
        })?;
        if let TypeKind::Unsupported(why) = &ty.kind {
            return Err(format!(
                "free variable `{}` cannot be captured: {why}",
                occ.name
            ));
        }
        let is_ref = ty.canon.starts_with('&');
        let mutated = scan.assigned.contains(&occ.name)
            || (!is_ref && scan.method_mutated.contains(&occ.name));
        let mode = match (mutated, &ty.kind) {
            (true, _) => CaptureMode::MutRef,
            (false, TypeKind::Copy) => CaptureMode::ByValue,
            (false, _) => CaptureMode::SharedRef,
        };
        if mode == CaptureMode::MutRef
            && let Some(why) = non_static_borrow(&ty.canon)?
        {
            return Err(format!(
                "free variable `{}` cannot be captured by `&mut`: its type `{}` contains {why}, which the helper's elided lifetimes cannot relate to the values written into it",
                occ.name, ty.canon
            ));
        }
        captures.push((
            CapturedVar {
                name: occ.name.clone(),
                ty: ty.canon,
                mode,
                ty_span: ty.span,
            },
            ty.kind,
        ));
    }

    // Validate every use of each capture against its mode and collect body rewrites.
    let mut rewrites = Vec::new();
    for (cap, kind) in &captures {
        let copy = *kind == TypeKind::Copy;
        let name = &cap.name;
        for occ in scan.occurrences.iter().filter(|o| o.name == *name) {
            if cap.mode != CaptureMode::ByValue && occ.in_move_closure {
                return Err(format!(
                    "`{name}` is used inside a `move` closure, which would capture the helper's reference instead of a copy"
                ));
            }
            let moved = || {
                Err(format!(
                    "owned `{name}` may be moved or used through an unknown method inside the block"
                ))
            };
            match (cap.mode, occ.ctx) {
                (CaptureMode::ByValue, _) => {}
                (CaptureMode::MutRef, UseCtx::AssignTarget) => {
                    rewrites.push((occ.span, format!("*{name}")));
                }
                (CaptureMode::MutRef, UseCtx::Shorthand) => {
                    if !copy {
                        return moved();
                    }
                    rewrites.push((occ.span, format!("{name}: *{name}")));
                }
                (
                    CaptureMode::MutRef,
                    UseCtx::Value
                    | UseCtx::OtherMethod
                    | UseCtx::FieldBase
                    | UseCtx::CallFunc
                    | UseCtx::TryExpr,
                ) if !copy => {
                    return moved();
                }
                (CaptureMode::MutRef, ctx) => {
                    let text = if ctx.needs_deref_parens() {
                        format!("(*{name})")
                    } else {
                        format!("*{name}")
                    };
                    rewrites.push((occ.span, text));
                }
                (CaptureMode::SharedRef, UseCtx::ReadMethod | UseCtx::IndexBase) => {}
                (CaptureMode::SharedRef, UseCtx::RefShared) => {
                    let span = scan
                        .ref_spans
                        .get(&occ.span.0)
                        .copied()
                        .ok_or_else(|| format!("unable to locate `&{name}`"))?;
                    rewrites.push((span, name.clone()));
                }
                (CaptureMode::SharedRef, _) => return moved(),
            }
        }
    }

    Ok(BlockDataflow {
        captures: captures.into_iter().map(|(c, _)| c).collect(),
        rewrites,
    })
}

// ---------------------------------------------------------------------------
// Pair planning
// ---------------------------------------------------------------------------

/// A statement-position expression located by byte span.
struct LocatedStmt<'ast> {
    expr: &'ast syn::Expr,
    has_semi: bool,
}

/// Find the expression statement of `func` whose byte span in `src` is exactly `span`.
fn locate_stmt<'ast>(
    src: &str,
    func: &'ast syn::ItemFn,
    span: (usize, usize),
) -> Result<LocatedStmt<'ast>, String> {
    struct Finder<'ast, 's> {
        src: &'s str,
        want: (usize, usize),
        found: Option<LocatedStmt<'ast>>,
        trailing_value: bool,
    }
    impl<'ast> Visit<'ast> for Finder<'ast, '_> {
        fn visit_block(&mut self, node: &'ast syn::Block) {
            let n = node.stmts.len();
            for (i, stmt) in node.stmts.iter().enumerate() {
                if let syn::Stmt::Expr(expr, semi) = stmt
                    && self.found.is_none()
                    && node_byte_span(self.src, expr).ok() == Some(self.want)
                {
                    let trailing = i + 1 == n && semi.is_none();
                    // A trailing block-like expression is the enclosing block's value; only
                    // `for`/`while` and `if` without `else` are unit by construction.
                    let unit = matches!(expr, syn::Expr::ForLoop(_) | syn::Expr::While(_))
                        || matches!(expr, syn::Expr::If(i) if i.else_branch.is_none());
                    if trailing && !unit {
                        self.trailing_value = true;
                    } else {
                        self.found = Some(LocatedStmt {
                            expr,
                            has_semi: semi.is_some(),
                        });
                    }
                }
            }
            syn::visit::visit_block(self, node);
        }

        fn visit_item(&mut self, _: &'ast syn::Item) {}
    }
    let mut finder = Finder {
        src,
        want: span,
        found: None,
        trailing_value: false,
    };
    finder.visit_block(&func.block);
    match finder.found {
        Some(found) => Ok(found),
        None if finder.trailing_value => Err(format!(
            "block {}..{} is the value of its enclosing block, not a unit statement",
            span.0, span.1
        )),
        None => Err(format!(
            "no statement-position block spans bytes {}..{} in `{}`",
            span.0, span.1, func.sig.ident
        )),
    }
}

/// Module path (inline `mod` names) of the module-level function `func` in `file`.
fn fn_module_path(file: &syn::File, func: &syn::ItemFn) -> Option<Vec<String>> {
    fn walk(items: &[syn::Item], func: &syn::ItemFn, path: &mut Vec<String>) -> bool {
        for item in items {
            match item {
                syn::Item::Fn(f)
                    if f.sig.ident == func.sig.ident
                        && ident_pos(&f.sig.ident) == ident_pos(&func.sig.ident) =>
                {
                    return true;
                }
                syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        path.push(m.ident.to_string());
                        if walk(inner, func, path) {
                            return true;
                        }
                        path.pop();
                    }
                }
                _ => {}
            }
        }
        false
    }
    let mut path = Vec::new();
    walk(&file.items, func, &mut path).then_some(path)
}

fn block_kind(expr: &syn::Expr) -> Option<&'static str> {
    Some(match expr {
        syn::Expr::Block(_) => "block",
        syn::Expr::ForLoop(_) => "for",
        syn::Expr::While(_) => "while",
        syn::Expr::Loop(_) => "loop",
        syn::Expr::If(_) => "if",
        syn::Expr::Match(_) => "match",
        _ => return None,
    })
}

fn slice(src: &str, start: usize, end: usize) -> Result<&str, String> {
    src.get(start..end)
        .ok_or_else(|| format!("byte span {start}..{end} is not valid in the source"))
}

/// `cfg` attributes of `func` as `(token string, source text)`.
fn cfg_attrs(src: &str, func: &syn::ItemFn) -> Result<Vec<(String, String)>, String> {
    func.attrs
        .iter()
        .filter(|a| {
            matches!(a.style, syn::AttrStyle::Outer) && attr_name(a).as_deref() == Some("cfg")
        })
        .map(|a| {
            let (s, e) = node_byte_span(src, a)?;
            Ok((
                a.to_token_stream().to_string(),
                slice(src, s, e)?.to_owned(),
            ))
        })
        .collect()
}

/// The block's source with the dataflow and optional literal-hole rewrites applied.
fn helper_body(
    src: &str,
    block: (usize, usize),
    dataflow: &BlockDataflow,
    literal_au: Option<&AntiUnification>,
) -> Result<String, String> {
    let mut edits = dataflow
        .rewrites
        .iter()
        .map(|(span, text)| {
            let (s, e) = (pos_byte(src, span.0)?, pos_byte(src, span.1)?);
            if s < block.0 || e > block.1 {
                return Err("capture rewrite leaves the block".to_owned());
            }
            // Guard against `/` immediately before `x` (e.g. `a/x` -> `a/*x` block comment).
            let replacement = if text.starts_with('*')
                && s > 0
                && src.as_bytes().get(s - 1) == Some(&b'/')
            {
                format!(" {text}")
            } else {
                text.clone()
            };
            Ok((s - block.0, e - block.0, replacement))
        })
        .collect::<Result<Vec<_>, String>>()?;
    if let Some(au) = literal_au {
        for (s, e, text) in au.site_edits()? {
            if s < block.0 || e > block.1 {
                return Err("literal hole rewrite leaves the block".to_owned());
            }
            edits.push((s - block.0, e - block.0, text));
        }
    }
    apply_byte_edits(slice(src, block.0, block.1)?, edits)
}

/// Synthetic `fn` whose parameters are the captures, used for the alpha-equivalence check.
fn probe_fn(
    src: &str,
    block: (usize, usize),
    dataflow: &BlockDataflow,
) -> Result<syn::ItemFn, String> {
    let params = dataflow
        .captures
        .iter()
        .map(|c| format!("{}: {}", c.name, c.ty))
        .collect::<Vec<_>>()
        .join(", ");
    let text = format!(
        "fn __vein_block({params}) {{ {} }}",
        slice(src, block.0, block.1)?
    );
    syn::parse_str::<syn::ItemFn>(&text).map_err(|e| format!("block probe does not parse: {e}"))
}

/// Plan extracting two identical inner blocks of same-file functions into one private
/// helper.
///
/// `left_fn` (canonical) and `right_fn` must be module-level functions of the same module
/// parsed from `src` (the source of `file`); `left_block_span` / `right_block_span` are the
/// exact byte spans of the two statement-position block expressions (excluding any
/// trailing `;`). On success the helper `fn <left_fn>_block_shared(<captures>)` is
/// inserted before `left_fn`, both blocks become calls, and the rewritten file is verified
/// to parse. Anything not provably safe is rejected with a descriptive reason.
/// Optional literal anti-unification settings for block extraction.
pub(super) struct BlockLiteralParams<'a> {
    pub(super) max_params: Option<usize>,
    pub(super) inferred_left: &'a BTreeMap<LiteralSpanKey, String>,
    pub(super) inferred_right: &'a BTreeMap<LiteralSpanKey, String>,
}

pub fn plan_same_file_block_extraction(
    src: &str,
    file: &syn::File,
    left_fn: &syn::ItemFn,
    left_block_span: (usize, usize),
    right_fn: &syn::ItemFn,
    right_block_span: (usize, usize),
) -> Result<BlockExtraction, String> {
    let empty = BTreeMap::new();
    let params = BlockLiteralParams {
        max_params: None,
        inferred_left: &empty,
        inferred_right: &empty,
    };
    plan_same_file_block_extraction_with_params(
        src,
        file,
        left_fn,
        left_block_span,
        right_fn,
        right_block_span,
        &params,
    )
}

/// [`plan_same_file_block_extraction`] with optional literal anti-unification (when both
/// `--extract-blocks` and `--parameterize` are enabled) and optional `--semantic`-inferred
/// numeric literal types for each enclosing function.
pub(super) fn plan_same_file_block_extraction_with_params(
    src: &str,
    file: &syn::File,
    left_fn: &syn::ItemFn,
    left_block_span: (usize, usize),
    right_fn: &syn::ItemFn,
    right_block_span: (usize, usize),
    literal_params: &BlockLiteralParams<'_>,
) -> Result<BlockExtraction, String> {
    let max_literal_params = literal_params.max_params;
    let inferred_left = literal_params.inferred_left;
    let inferred_right = literal_params.inferred_right;
    let (l, r) = (left_block_span, right_block_span);
    if l.0 < r.1 && r.0 < l.1 {
        return Err("the two blocks overlap".to_owned());
    }
    for func in [left_fn, right_fn] {
        if func.sig.constness.is_some() {
            return Err(format!(
                "`{}` is a `const fn`, which cannot call a non-const helper",
                func.sig.ident
            ));
        }
        if func.sig.unsafety.is_some() {
            return Err(format!(
                "`{}` is an `unsafe fn`, whose body is an unsafe context the helper would lose",
                func.sig.ident
            ));
        }
    }
    let left_mod = fn_module_path(file, left_fn)
        .ok_or_else(|| format!("`{}` is not a module-level function", left_fn.sig.ident))?;
    let right_mod = fn_module_path(file, right_fn)
        .ok_or_else(|| format!("`{}` is not a module-level function", right_fn.sig.ident))?;
    if left_mod != right_mod {
        return Err("the two functions live in different inline modules".to_owned());
    }

    let left = locate_stmt(src, left_fn, l)?;
    let right = locate_stmt(src, right_fn, r)?;
    let (Some(lk), Some(rk)) = (block_kind(left.expr), block_kind(right.expr)) else {
        return Err("only `{}`/`for`/`while`/`loop`/`if`/`match` blocks are extracted".to_owned());
    };
    if lk != rk {
        return Err(format!("block kinds differ (`{lk}` vs `{rk}`)"));
    }

    let left_df = analyze_block_dataflow(left_fn, left.expr)?;
    let right_df = analyze_block_dataflow(right_fn, right.expr)?;
    if left_df.captures.len() != right_df.captures.len() {
        return Err(format!(
            "blocks capture different numbers of variables ({} vs {})",
            left_df.captures.len(),
            right_df.captures.len()
        ));
    }
    for (lc, rc) in left_df.captures.iter().zip(&right_df.captures) {
        if lc.mode != rc.mode {
            return Err(format!(
                "captures `{}` and `{}` need different passing modes ({:?} vs {:?})",
                lc.name, rc.name, lc.mode, rc.mode
            ));
        }
        if lc.ty != rc.ty {
            return Err(format!(
                "captures `{}` and `{}` have different types (`{}` vs `{}`)",
                lc.name, rc.name, lc.ty, rc.ty
            ));
        }
    }
    let env = FileImportEnv::from_file(file).pattern_env();
    let literal_au = match check_strict_alpha_equivalence(
        &probe_fn(src, l, &left_df)?,
        &env,
        &probe_fn(src, r, &right_df)?,
        &env,
    ) {
        EquivalenceCheck::StrictMatch => None,
        EquivalenceCheck::LiteralOnlyDivergence(_) => {
            let Some(max_params) = max_literal_params else {
                return Err("blocks differ in literals".to_owned());
            };
            let extra_taken: BTreeSet<String> = left_df
                .captures
                .iter()
                .chain(&right_df.captures)
                .map(|c| c.name.clone())
                .collect();
            Some(anti_unify_expr_with_inferred(
                src,
                left.expr,
                right.expr,
                max_params,
                inferred_left,
                inferred_right,
                &extra_taken,
            )?)
        }
        EquivalenceCheck::NotEquivalent(reason) => {
            return Err(format!("blocks are not alpha-equivalent: {reason}"));
        }
    };

    let (left_cfg, right_cfg) = (cfg_attrs(src, left_fn)?, cfg_attrs(src, right_fn)?);
    let cfg_keys =
        |c: &[(String, String)]| c.iter().map(|(k, _)| k.clone()).collect::<BTreeSet<_>>();
    if cfg_keys(&left_cfg) != cfg_keys(&right_cfg) {
        return Err("the two functions have different `cfg` attributes".to_owned());
    }

    let taken = file_idents(file);
    let base = format!("{}_block_shared", left_fn.sig.ident.unraw());
    let helper_name = if taken.contains(&base) {
        (1usize..)
            .map(|i| format!("{base}_{i}"))
            .find(|n| !taken.contains(n))
            .unwrap_or(base)
    } else {
        base
    };

    let insert_at = fn_item_start_byte(src, &left_fn.attrs, &left_fn.vis, &left_fn.sig)?;
    let indent = line_indent_at_offset(src, insert_at);
    let mut param_parts: Vec<String> = left_df.captures.iter().map(|c| c.param(src)).collect();
    if let Some(au) = &literal_au {
        param_parts.extend(au.holes.iter().map(|h| format!("{}: {}", h.name, h.ty)));
    }
    let params = param_parts.join(", ");
    let body = helper_body(src, l, &left_df, literal_au.as_ref())?;
    let semi = if left.has_semi { ";" } else { "" };
    let attrs: String = left_cfg
        .iter()
        .map(|(_, text)| format!("{text}\n{indent}"))
        .collect();
    let helper =
        format!("{attrs}fn {helper_name}({params}) {{\n{indent}    {body}{semi}\n{indent}}}");
    syn::parse_str::<syn::ItemFn>(&helper)
        .map_err(|e| format!("synthesized helper `{helper_name}` does not parse: {e}"))?;

    let call = |df: &BlockDataflow, extra_args: Vec<String>| {
        let args = df
            .captures
            .iter()
            .map(CapturedVar::arg)
            .chain(extra_args)
            .collect::<Vec<_>>()
            .join(", ");
        format!("{helper_name}({args})")
    };
    let (left_extra, right_extra) = match &literal_au {
        Some(au) => (au.left_args(), au.right_args()),
        None => (Vec::new(), Vec::new()),
    };
    let (left_call, right_call) = (call(&left_df, left_extra), call(&right_df, right_extra));
    let replacement = |call: &str, has_semi: bool| {
        if has_semi {
            call.to_owned()
        } else {
            format!("{call};")
        }
    };
    let edits = vec![
        (insert_at, insert_at, format!("{helper}\n\n{indent}")),
        (l.0, l.1, replacement(&left_call, left.has_semi)),
        (r.0, r.1, replacement(&right_call, right.has_semi)),
    ];
    let rewritten = apply_byte_edits(src, edits.clone())?;
    syn::parse_file(&rewritten).map_err(|e| format!("rewritten file does not parse: {e}"))?;

    Ok(BlockExtraction {
        helper_name,
        helper,
        left_call,
        right_call,
        captures: left_df.captures,
        literal_param_count: literal_au.as_ref().map_or(0, |au| au.holes.len()),
        edits,
        rewritten,
    })
}

#[cfg(test)]
mod tests {
    use super::super::edits::line_col_to_byte_offset;
    use super::*;

    fn fn_named<'f>(file: &'f syn::File, name: &str) -> &'f syn::ItemFn {
        fn walk<'f>(items: &'f [syn::Item], name: &str) -> Option<&'f syn::ItemFn> {
            items.iter().find_map(|i| match i {
                syn::Item::Fn(f) if f.sig.ident == name => Some(f),
                syn::Item::Mod(m) => m.content.as_ref().and_then(|(_, c)| walk(c, name)),
                _ => None,
            })
        }
        walk(&file.items, name).unwrap()
    }

    /// Byte span of the `nth` occurrence of `needle` through the end of its brace-balanced
    /// block (the first `{ ... }` after it).
    fn block_span(src: &str, needle: &str, nth: usize) -> (usize, usize) {
        let start = src.match_indices(needle).nth(nth).unwrap().0;
        let open = start + src[start..].find('{').unwrap();
        let mut depth = 0usize;
        for (i, ch) in src[open..].char_indices() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        return (start, open + i + 1);
                    }
                }
                _ => {}
            }
        }
        panic!("unbalanced block");
    }

    fn plan_at(
        src: &str,
        (left, left_needle): (&str, &str),
        (right, right_needle): (&str, &str),
    ) -> Result<BlockExtraction, String> {
        let file = syn::parse_file(src).unwrap();
        let left_nth = 0;
        let right_nth = usize::from(left_needle == right_needle);
        plan_same_file_block_extraction(
            src,
            &file,
            fn_named(&file, left),
            block_span(src, left_needle, left_nth),
            fn_named(&file, right),
            block_span(src, right_needle, right_nth),
        )
    }

    fn plan(src: &str, left: &str, right: &str, needle: &str) -> Result<BlockExtraction, String> {
        plan_at(src, (left, needle), (right, needle))
    }

    fn lc(pos: Pos) -> proc_macro2::LineColumn {
        proc_macro2::LineColumn {
            line: pos.0,
            column: pos.1,
        }
    }

    const LOOPS: &str = "\
fn total(items: &[u64], bias: u64) -> u64 {
    let mut sum: u64 = bias;
    for v in items {
        sum = sum.wrapping_add(*v);
        sum ^= v.rotate_left(3);
    }
    sum
}

fn checksum(data: &[u64]) -> u64 {
    let mut acc = 7u64;
    for x in data {
        acc = acc.wrapping_add(*x);
        acc ^= x.rotate_left(3);
    }
    acc.wrapping_mul(31)
}
";

    #[test]
    fn identical_loops_extract_one_helper_with_mut_capture() {
        let ex = plan(LOOPS, "total", "checksum", "for ").unwrap();
        assert_eq!(ex.helper_name, "total_block_shared");
        assert_eq!(
            ex.captures
                .iter()
                .map(|c| (c.name.as_str(), c.mode))
                .collect::<Vec<_>>(),
            vec![
                ("items", CaptureMode::ByValue),
                ("sum", CaptureMode::MutRef)
            ]
        );
        assert!(
            ex.helper
                .starts_with("fn total_block_shared(items: &[u64], sum: &mut u64) {"),
            "{}",
            ex.helper
        );
        assert!(
            ex.helper.contains("*sum = (*sum).wrapping_add(*v);"),
            "{}",
            ex.helper
        );
        assert!(
            ex.helper.contains("*sum ^= v.rotate_left(3);"),
            "{}",
            ex.helper
        );
        assert_eq!(ex.left_call, "total_block_shared(items, &mut sum)");
        assert_eq!(ex.right_call, "total_block_shared(data, &mut acc)");
        assert!(
            ex.rewritten.contains(
                "    let mut sum: u64 = bias;\n    total_block_shared(items, &mut sum);\n    sum\n"
            ),
            "{}",
            ex.rewritten
        );
        assert!(
            ex.rewritten
                .contains("    let mut acc = 7u64;\n    total_block_shared(data, &mut acc);\n"),
            "{}",
            ex.rewritten
        );
        let file = syn::parse_file(&ex.rewritten).unwrap();
        let fns: Vec<String> = file
            .items
            .iter()
            .filter_map(|i| match i {
                syn::Item::Fn(f) => Some(f.sig.ident.to_string()),
                _ => None,
            })
            .collect();
        assert_eq!(fns, vec!["total_block_shared", "total", "checksum"]);
        // Exactly one copy of the loop remains.
        assert_eq!(ex.rewritten.matches("rotate_left").count(), 1);
    }

    #[test]
    fn read_only_containers_pass_by_shared_reference() {
        let src = "\
fn a(names: Vec<String>, limit: usize) -> usize {
    let mut hits: usize = 0;
    if names.len() > limit {
        hits += names.iter().filter(|n| n.is_empty()).count();
        hits += count_all(&names);
    }
    hits
}

fn b(list: Vec<String>, cap: usize) -> usize {
    let mut found: usize = 0;
    if list.len() > cap {
        found += list.iter().filter(|n| n.is_empty()).count();
        found += count_all(&list);
    }
    found + 1
}

fn count_all(v: &Vec<String>) -> usize { v.len() }
";
        let ex = plan_at(src, ("a", "if names"), ("b", "if list")).unwrap();
        assert!(
            ex.helper.starts_with(
                "fn a_block_shared(names: &Vec<String>, limit: usize, hits: &mut usize) {"
            ),
            "{}",
            ex.helper
        );
        assert!(ex.helper.contains("count_all(names)"), "{}", ex.helper);
        assert!(ex.helper.contains("*hits += names.iter()"), "{}", ex.helper);
        assert_eq!(ex.right_call, "a_block_shared(&list, cap, &mut found)");
    }

    fn reject(src: &str, left: &str, right: &str, needle: &str, why: &str) {
        let err = plan(src, left, right, needle).unwrap_err();
        assert!(err.contains(why), "expected `{why}` in: {err}\n{src}");
    }

    #[test]
    fn escaping_control_flow_is_rejected() {
        let ret = "fn a(n: u64) -> u64 { let mut s: u64 = 0; if n > 3 { s += 1; return s; } s }\nfn b(m: u64) -> u64 { let mut t: u64 = 0; if m > 3 { t += 1; return t; } t }\n";
        reject(ret, "a", "b", "if ", "`return`");

        let brk = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { if *x > 3 { s += 1; break; } } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; for y in ys { if *y > 3 { t += 1; break; } } t }\n";
        reject(brk, "a", "b", "if *", "`break`");

        let labeled = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; 'o: for x in xs { for _ in 0..2u8 { s += *x; continue 'o; } } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; 'o: for y in ys { for _ in 0..2u8 { t += *y; continue 'o; } } t }\n";
        reject(labeled, "a", "b", "for _", "`continue`");

        let question = "fn a(v: Option<u64>) -> Option<u64> { let mut s: u64 = 0; if s == 0 { s += v?; } Some(s) }\nfn b(w: Option<u64>) -> Option<u64> { let mut t: u64 = 0; if t == 0 { t += w?; } Some(t) }\n";
        reject(question, "a", "b", "if ", "`?`");
    }

    #[test]
    fn mut_captures_of_borrowed_types_are_rejected() {
        // `fn h(cur: &mut &str, second: &str) { *cur = second; }` does not borrow-check.
        let reassigned = "fn a(first: &str, second: &str, on: bool) -> usize { let mut cur: &str = first; if on { cur = second; } cur.len() }\nfn b(head: &str, tail: &str, on: bool) -> usize { let mut pick: &str = head; if on { pick = tail; } pick.len() }\n";
        let err = plan(reassigned, "a", "b", "if on").unwrap_err();
        assert!(
            err.contains("`cur` cannot be captured by `&mut`")
                && err.contains("non-`'static` reference `& str`"),
            "{err}"
        );

        // `fn h(buf: &mut Vec<&str>, item: &str) { (*buf).push(item); }` does not either.
        let pushed = "fn a(items: &[u64], item: &str) -> usize { let mut buf: Vec<&str> = Vec::new(); for x in items { if *x > 3 { buf.push(item); } } buf.len() }\nfn b(vals: &[u64], name: &str) -> usize { let mut out: Vec<&str> = Vec::new(); for v in vals { if *v > 3 { out.push(name); } } out.len() }\n";
        reject(
            pushed,
            "a",
            "b",
            "for ",
            "`buf` cannot be captured by `&mut`: its type `Vec < & str >`",
        );

        // `'_` lifetimes are rejected too; `'static` borrows stay extractable.
        let elided = "fn a(items: &[u64], item: &'static str) -> usize { let mut buf: Vec<std::borrow::Cow<'_, str>> = Vec::new(); for x in items { if *x > 3 { buf.push(item.into()); } } buf.len() }\nfn b(vals: &[u64], name: &'static str) -> usize { let mut out: Vec<std::borrow::Cow<'_, str>> = Vec::new(); for v in vals { if *v > 3 { out.push(name.into()); } } out.len() }\n";
        reject(elided, "a", "b", "for ", "an elided `'_` lifetime");
        let fixed = "fn a(first: &'static str, second: &'static str, on: bool) -> usize { let mut cur: &'static str = first; if on { cur = second; } cur.len() }\nfn b(head: &'static str, tail: &'static str, on: bool) -> usize { let mut pick: &'static str = head; if on { pick = tail; } pick.len() }\n";
        let ex = plan(fixed, "a", "b", "if on").unwrap();
        assert!(
            ex.helper.contains("cur: &mut &'static str"),
            "{}",
            ex.helper
        );
    }

    #[test]
    fn inner_loop_break_and_closure_return_are_kept() {
        let src = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { if *x > 3 { break; } s += xs.iter().map(|y| { return *y; }).sum::<u64>(); } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; for y in ys { if *y > 3 { break; } t += ys.iter().map(|y| { return *y; }).sum::<u64>(); } t }\n";
        let ex = plan(src, "a", "b", "for ").unwrap();
        assert_eq!(ex.left_call, "a_block_shared(xs, &mut s)");
    }

    #[test]
    fn unsafe_or_opaque_blocks_are_rejected() {
        let untyped = "fn a(xs: &[u64]) -> u64 { let mut s = 0; for x in xs { s += *x; } s }\nfn b(ys: &[u64]) -> u64 { let mut t = 0; for y in ys { t += *y; } t }\n";
        reject(untyped, "a", "b", "for ", "cannot be proven");

        let self_ref = "struct S; impl S { fn k(&self) -> u64 { 1 } }\nfn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { s += *x + Self::K; } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; for y in ys { t += *y + Self::K; } t }\n";
        reject(self_ref, "a", "b", "for ", "`self`");

        let macro_use = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { s += *x; println!(\"{s}\"); } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; for y in ys { t += *y; println!(\"{t}\"); } t }\n";
        reject(macro_use, "a", "b", "for ", "macro `println!`");

        let unsafe_block = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { s += unsafe { *(x as *const u64) }; } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; for y in ys { t += unsafe { *(y as *const u64) }; } t }\n";
        reject(unsafe_block, "a", "b", "for ", "`unsafe`");

        let local_static = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { static K: u64 = 1; s += *x + K; } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; for y in ys { static K: u64 = 1; t += *y + K; } t }\n";
        reject(local_static, "a", "b", "for ", "nested item");

        let moved = "fn a(xs: Vec<u64>) -> u64 { let mut s: u64 = 0; if s == 0 { for x in xs { s += x; } } s }\nfn b(ys: Vec<u64>) -> u64 { let mut t: u64 = 0; if t == 0 { for y in ys { t += y; } } t }\n";
        reject(moved, "a", "b", "if ", "moved");

        let shadowed = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; let s: u64 = s + 1; let mut q: u64 = s; for x in xs { q += *x; } q }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; let t: u64 = t + 1; let mut r: u64 = t; for y in ys { r += *y; } r }\n";
        assert!(plan(shadowed, "a", "b", "for ").is_ok());
        let ambiguous = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; let mut s: u64 = s + 1; for x in xs { s += *x; } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; let mut t: u64 = t + 1; for y in ys { t += *y; } t }\n";
        reject(ambiguous, "a", "b", "for ", "shadowing");

        let move_closure = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { let mut f = move || s += *x; f(); } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; for y in ys { let mut f = move || t += *y; f(); } t }\n";
        reject(move_closure, "a", "b", "for ", "`move` closure");
    }

    #[test]
    fn mismatched_blocks_are_rejected() {
        let types = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { s += *x; } s }\nfn b(ys: &[u32]) -> u32 { let mut t: u32 = 0; for y in ys { t += *y; } t }\n";
        reject(types, "a", "b", "for ", "different types");

        let shape = "fn a(xs: &[u64]) -> u64 { let mut s: u64 = 0; for x in xs { s += *x; } s }\nfn b(ys: &[u64]) -> u64 { let mut t: u64 = 0; for y in ys { t -= *y; } t }\n";
        reject(shape, "a", "b", "for ", "not alpha-equivalent");

        let order = "fn a(xs: &[u64], k: u64) -> u64 { let mut s: u64 = 0; for x in xs { s += *x * k; } s }\nfn b(ys: &[u64], k: u64) -> u64 { let mut t: u64 = 0; for y in ys { t += k * *y; } t }\n";
        assert!(plan(order, "a", "b", "for ").is_err());
    }

    #[test]
    fn dataflow_reports_first_use_order_and_rewrites() {
        let src = "fn f(items: &[u64], scale: u64) { let mut out: Vec<u64> = Vec::new(); for v in items { out.push(*v * scale); } }";
        let file = syn::parse_file(src).unwrap();
        let func = fn_named(&file, "f");
        let syn::Stmt::Expr(block, _) = &func.block.stmts[1] else {
            panic!("expected loop");
        };
        let df = analyze_block_dataflow(func, block).unwrap();
        let summary: Vec<(&str, &str, CaptureMode)> = df
            .captures
            .iter()
            .map(|c| (c.name.as_str(), c.ty.as_str(), c.mode))
            .collect();
        assert_eq!(
            summary,
            vec![
                ("items", "& [u64]", CaptureMode::ByValue),
                ("out", "Vec < u64 >", CaptureMode::MutRef),
                ("scale", "u64", CaptureMode::ByValue),
            ]
        );
        assert_eq!(df.rewrites.len(), 1);
        let (span, text) = &df.rewrites[0];
        assert_eq!(text, "(*out)");
        let start = line_col_to_byte_offset(src, lc(span.0)).unwrap();
        assert_eq!(&src[start..start + 3], "out");
    }

    #[test]
    fn helper_name_avoids_collisions_and_nested_modules_work() {
        let src = "mod m {\n    fn total_block_shared() {}\n\n    pub fn total(xs: &[u64]) -> u64 {\n        let mut s: u64 = 0;\n        for x in xs {\n            s += *x;\n        }\n        s\n    }\n\n    pub fn other(ys: &[u64]) -> u64 {\n        let mut t: u64 = 1;\n        for y in ys {\n            t += *y;\n        }\n        t\n    }\n}\n";
        let ex = plan(src, "total", "other", "for ").unwrap();
        assert_eq!(ex.helper_name, "total_block_shared_1");
        assert!(
            ex.rewritten
                .contains("    fn total_block_shared_1(xs: &[u64], s: &mut u64) {\n"),
            "{}",
            ex.rewritten
        );
    }

    #[test]
    fn derived_local_types_extract_repeated_loops_in_same_function() {
        let src = "\
fn scan_spans(tokens: &[u8]) -> usize {
    let mut idx = 0usize;
    while idx < tokens.len() {
        if tokens[idx] == b',' {
            break;
        }
        idx += 1;
    }
    let body_start = idx + 1;
    let mut body_end = body_start;
    while body_end < tokens.len() {
        if tokens[body_end] == b',' {
            break;
        }
        body_end += 1;
    }
    body_end
}
";
        let ex = plan(src, "scan_spans", "scan_spans", "while ").unwrap();
        assert_eq!(ex.literal_param_count, 0);
        assert!(
            ex.helper
                .starts_with("fn scan_spans_block_shared(idx: &mut usize, tokens: &[u8]) {"),
            "{}",
            ex.helper
        );
        assert!(
            ex.helper.contains("while *idx < tokens.len()")
                && ex.helper.contains("if tokens[*idx] == b','")
                && ex.helper.contains("*idx += 1;")
                && !ex.helper.contains("(*idx)"),
            "expected clean `*idx` without unused parens:\n{}",
            ex.helper
        );
        assert_eq!(ex.left_call, "scan_spans_block_shared(&mut idx, tokens)");
        assert_eq!(
            ex.right_call,
            "scan_spans_block_shared(&mut body_end, tokens)"
        );
    }

    #[test]
    fn mut_deref_rewrites_omit_unused_parens_and_keep_required_postfix_parens() {
        let src = "\
struct Mark {
    idx: usize,
}

fn sink(_n: usize, _r: &Vec<u8>, _m: &mut Vec<u8>) {}

fn parse_a(tokens: &[u8]) -> usize {
    let mut idx = 0usize;
    let mut sum = 1u64;
    let mut out = Vec::<u8>::new();
    while idx < tokens.len() {
        let b = tokens[idx];
        let next = idx + 1;
        let wide = idx as u64;
        let q = 10/idx;
        let _mark = Mark { idx };
        sum = sum.wrapping_add(wide.wrapping_add(b as u64).wrapping_add(q as u64));
        out.push(b);
        let _first = out[0];
        sink(next, &out, &mut out);
        idx += 1;
    }
    idx + sum as usize + out.len()
}

fn parse_b(bytes: &[u8]) -> usize {
    let mut idx = 0usize;
    let mut acc = 1u64;
    let mut buf = Vec::<u8>::new();
    while idx < bytes.len() {
        let c = bytes[idx];
        let step = idx + 1;
        let wide = idx as u64;
        let q = 10/idx;
        let _mark = Mark { idx };
        acc = acc.wrapping_add(wide.wrapping_add(c as u64).wrapping_add(q as u64));
        buf.push(c);
        let _first = buf[0];
        sink(step, &buf, &mut buf);
        idx += 1;
    }
    idx + acc as usize + buf.len()
}
";
        let ex = plan(src, "parse_a", "parse_b", "while ").unwrap();
        assert!(ex.helper.contains("while *idx < tokens.len()"), "{}", ex.helper);
        assert!(ex.helper.contains("let b = tokens[*idx];"), "{}", ex.helper);
        assert!(ex.helper.contains("let next = *idx + 1;"), "{}", ex.helper);
        assert!(ex.helper.contains("let wide = *idx as u64;"), "{}", ex.helper);
        assert!(
            ex.helper.contains("let q = 10/ *idx;"),
            "division without space must avoid `/*` comment:\n{}",
            ex.helper
        );
        assert!(
            ex.helper.contains("let _mark = Mark { idx: *idx };"),
            "{}",
            ex.helper
        );
        assert!(
            ex.helper.contains("*sum = (*sum).wrapping_add("),
            "method receiver must keep parens:\n{}",
            ex.helper
        );
        assert!(
            ex.helper.contains("(*out).push(b);"),
            "mutating method receiver must keep parens:\n{}",
            ex.helper
        );
        assert!(
            ex.helper.contains("let _first = (*out)[0];"),
            "index base must keep parens:\n{}",
            ex.helper
        );
        assert!(
            ex.helper.contains("sink(next, &*out, &mut *out);"),
            "reborrows should emit `&*out` / `&mut *out`:\n{}",
            ex.helper
        );
        assert!(
            !ex.helper.contains("(*idx)"),
            "value uses of `idx` must not emit unused parens:\n{}",
            ex.helper
        );
    }

    #[test]
    fn inferred_slice_vec_indexing_as_bytes_and_as_slice_with_negative_controls() {
        // 1. `String::as_bytes()` and `&str::as_bytes()` infer `&[u8]`, and `bytes[i]` infers `u8`.
        let as_bytes_and_index = "\
fn count_str(text: &str, pos: usize) -> usize {
    let bytes = text.as_bytes();
    let needle = bytes[pos];
    let mut hits = 0usize;
    for b in bytes {
        if *b == needle {
            hits += 1;
        }
    }
    hits
}

fn count_string(owned: String, idx: usize) -> usize {
    let raw = owned.as_bytes();
    let target = raw[idx];
    let mut total = 0usize;
    for byte in raw {
        if *byte == target {
            total += 1;
        }
    }
    total
}
";
        let ex = plan(as_bytes_and_index, "count_str", "count_string", "for ").unwrap();
        assert!(
            ex.helper
                .starts_with("fn count_str_block_shared(bytes: & [u8], needle: u8, hits: &mut usize) {"),
            "{}",
            ex.helper
        );

        // 2. `Vec::as_slice()`, `&Vec::as_slice()`, and `Vec<u8>` indexing `buf[0]` / `slice[i]`.
        let as_slice_and_vec_index = "\
fn scan_owned_vec(buf: Vec<u8>) -> usize {
    let slice = buf.as_slice();
    let first = buf[0];
    let mut hits = 0usize;
    for b in slice {
        if *b == first {
            hits += 1;
        }
    }
    hits
}

fn scan_ref_vec(data: &Vec<u8>) -> usize {
    let view = data.as_slice();
    let head = data.as_slice()[0];
    let mut total = 0usize;
    for byte in view {
        if *byte == head {
            total += 1;
        }
    }
    total
}
";
        let ex = plan(
            as_slice_and_vec_index,
            "scan_owned_vec",
            "scan_ref_vec",
            "for ",
        )
        .unwrap();
        assert!(
            ex.helper
                .starts_with("fn scan_owned_vec_block_shared(slice: & [u8], first: u8, hits: &mut usize) {"),
            "{}",
            ex.helper
        );

        // 3. Negative controls: range index, unknown index, negative literal, HashMap index,
        //    unsupported element struct, and generic element type MUST all stay rejected.
        let range_index = "\
fn a(bytes: &[u8]) -> usize {
    let sub = &bytes[0..2];
    let mut s = 0usize;
    for b in sub { s += *b as usize; }
    s
}
fn b(raw: &[u8]) -> usize {
    let part = &raw[0..2];
    let mut t = 0usize;
    for c in part { t += *c as usize; }
    t
}
";
        reject(range_index, "a", "b", "for ", "cannot be proven");

        let unknown_index = "\
fn pick() -> usize { 0 }
fn a(bytes: &[u8]) -> usize {
    let k = pick();
    let target = bytes[k];
    let mut s = 0usize;
    for b in bytes { if *b == target { s += 1; } }
    s
}
fn b(raw: &[u8]) -> usize {
    let k = pick();
    let want = raw[k];
    let mut t = 0usize;
    for c in raw { if *c == want { t += 1; } }
    t
}
";
        reject(unknown_index, "a", "b", "for ", "cannot be proven");

        let neg_index = "\
fn a(bytes: &[u8]) -> usize {
    let target = bytes[-1];
    let mut s = 0usize;
    for b in bytes { if *b == target { s += 1; } }
    s
}
fn b(raw: &[u8]) -> usize {
    let want = raw[-1];
    let mut t = 0usize;
    for c in raw { if *c == want { t += 1; } }
    t
}
";
        reject(neg_index, "a", "b", "for ", "cannot be proven");

        let map_index = "\
use std::collections::HashMap;
fn a(map: &HashMap<usize, u8>, bytes: &[u8]) -> usize {
    let target = map[&0usize];
    let mut s = 0usize;
    for b in bytes { if *b == target { s += 1; } }
    s
}
fn b(tbl: &HashMap<usize, u8>, raw: &[u8]) -> usize {
    let want = tbl[&0usize];
    let mut t = 0usize;
    for c in raw { if *c == want { t += 1; } }
    t
}
";
        reject(map_index, "a", "b", "for ", "cannot be proven");

        let custom_elem = "\
#[derive(Clone, Copy, PartialEq, Eq)]
struct Tag(u8);
fn a(items: &[Tag]) -> usize {
    let target = items[0];
    let mut s = 0usize;
    for x in items { if *x == target { s += 1; } }
    s
}
fn b(vals: &[Tag]) -> usize {
    let want = vals[0];
    let mut t = 0usize;
    for y in vals { if *y == want { t += 1; } }
    t
}
";
        reject(custom_elem, "a", "b", "for ", "cannot be proven");

        let generic_elem = "\
fn a<T: Copy + PartialEq>(items: &[T]) -> usize {
    let target = items[0];
    let mut s = 0usize;
    for _ in 0..2usize { let _ = target; s += 1; }
    s
}
fn b<T: Copy + PartialEq>(vals: &[T]) -> usize {
    let want = vals[0];
    let mut t = 0usize;
    for _ in 0..2usize { let _ = want; t += 1; }
    t
}
";
        reject(generic_elem, "a", "b", "for ", "cannot be proven");
    }

    #[test]
    fn shadowed_unknown_local_does_not_leak_outer_type() {
        let src = "\
fn a(xs: &[u64]) -> u64 {
    let x = 0usize;
    let x = unknown_call();
    let mut y = x;
    for v in xs {
        y += *v;
    }
    0
}

fn b(ys: &[u64]) -> u64 {
    let x = 0usize;
    let x = unknown_call();
    let mut z = x;
    for w in ys {
        z += *w;
    }
    0
}
";
        reject(src, "a", "b", "for ", "cannot be proven");
    }

    #[test]
    fn literal_divergent_blocks_parameterize_when_enabled() {
        let src = "\
fn log_alpha(items: &[&str]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for item in items {
        if item.starts_with(\"alpha:\") {
            out.push(item.to_owned());
        }
    }
    out
}

fn log_beta(entries: &[&str]) -> Vec<String> {
    let mut buf: Vec<String> = Vec::new();
    for entry in entries {
        if entry.starts_with(\"beta:\") {
            buf.push(entry.to_owned());
        }
    }
    buf
}
";
        // Without literal parameterization, rejected cleanly.
        reject(src, "log_alpha", "log_beta", "for ", "blocks differ in literals");

        // With literal parameterization enabled, extracts a helper taking `param_0: &'static str`.
        let file = syn::parse_file(src).unwrap();
        let empty = BTreeMap::new();
        let params = BlockLiteralParams {
            max_params: Some(4),
            inferred_left: &empty,
            inferred_right: &empty,
        };
        let ex = plan_same_file_block_extraction_with_params(
            src,
            &file,
            fn_named(&file, "log_alpha"),
            block_span(src, "for item", 0),
            fn_named(&file, "log_beta"),
            block_span(src, "for entry", 0),
            &params,
        )
        .unwrap();
        assert_eq!(ex.literal_param_count, 1);
        assert!(
            ex.helper.starts_with(
                "fn log_alpha_block_shared(items: &[&str], out: &mut Vec<String>, param_0: &'static str) {"
            ),
            "{}",
            ex.helper
        );
        assert!(ex.helper.contains("item.starts_with(param_0)"), "{}", ex.helper);
        assert_eq!(
            ex.left_call,
            "log_alpha_block_shared(items, &mut out, \"alpha:\")"
        );
        assert_eq!(
            ex.right_call,
            "log_alpha_block_shared(entries, &mut buf, \"beta:\")"
        );

        // Negative control: literal in match LHS pattern inside a block MUST stay rejected.
        let pat_src = "\
fn pat_alpha(items: &[u8]) -> usize {
    let mut hits: usize = 0;
    for b in items {
        match *b {
            1u8 => hits += 1,
            _ => {}
        }
    }
    hits
}

fn pat_beta(bytes: &[u8]) -> usize {
    let mut count: usize = 0;
    for c in bytes {
        match *c {
            2u8 => count += 1,
            _ => {}
        }
    }
    count
}
";
        let pat_file = syn::parse_file(pat_src).unwrap();
        let err = plan_same_file_block_extraction_with_params(
            pat_src,
            &pat_file,
            fn_named(&pat_file, "pat_alpha"),
            block_span(pat_src, "for b", 0),
            fn_named(&pat_file, "pat_beta"),
            block_span(pat_src, "for c", 0),
            &params,
        )
        .unwrap_err();
        assert!(
            err.contains("not in a plain expression position"),
            "expected pattern literal rejection, got: {err}"
        );
    }
}
