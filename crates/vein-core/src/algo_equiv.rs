//! Pure, zero-I/O bounded e-graph algorithmic equivalence engine.
//!
//! Lowers pure, non-test Rust functions into a compact functional expression IR
//! ([`AlgoExpr`]), converting imperative control flow (`for` loops with early returns,
//! mutable accumulator loops, guard chains, and `Option` matches) into canonical
//! iterator/boolean/option combinators. A bounded union-find e-graph ([`AlgoEGraph`],
//! capped at [`MAX_ENODES`] e-nodes and [`MAX_SATURATION_ITERS`] saturation rounds)
//! saturates algebraic equivalences (commutativity, De Morgan, double negation,
//! comparison duality, and iterator `all`/`any` duality) and extracts a deterministic
//! canonical IR string and BLAKE3 fingerprint.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use quote::ToTokens as _;
use syn::visit::Visit;

use crate::extract::lean_proof::{
    DESUGARED_SELF_PARAM, FlatAdtMap, collect_flat_adts, collect_nonempty_vars_from_cond,
    collect_pure_impl_methods, expr_nonneg_int_lit, expr_seq_base_ident,
};
use crate::extract::{
    LeanSynthesisContext, synthesize_differential_test, synthesize_lean_equiv_theorem_with_context,
    synthesize_vermilion_equiv_harness,
};
use crate::macro_ast::{ParsedMacroBody, parse_known_macro};
use crate::normalize::{
    PrimitiveConstMap, PrimitiveConstScope, canonicalize_fn_block, collect_primitive_consts,
    extract_syn_file, strip_parens_expr,
};
use crate::scope::ConstScope;

/// Hard ceiling on e-nodes stored in one [`AlgoEGraph`] instance.
pub const MAX_ENODES: usize = 512;

/// Hard ceiling on equality-saturation iterations per [`AlgoEGraph`].
pub const MAX_SATURATION_ITERS: usize = 8;

/// Hard ceiling on IR nodes produced while lowering a single function (guards against
/// exponential `let`-substitution blowup).
const MAX_LOWER_NODES: usize = 256;

/// Maximum inline depth for pure same-file helper calls during lowering.
const MAX_HELPER_INLINE_DEPTH: usize = 2;

/// Primitive literal in [`AlgoExpr`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AlgoLit {
    Unit,
    Bool(bool),
    Int(i128),
    Char(char),
    Byte(u8),
    Str(String),
    ByteStr(Vec<u8>),
}

/// Pure unary operator in [`AlgoExpr`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AlgoUnaryOp {
    Not,
    Neg,
}

/// Pure binary operator in [`AlgoExpr`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AlgoBinOp {
    And,
    Or,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    CheckedAdd,
    CheckedSub,
    SaturatingAdd,
    SaturatingSub,
    BitOr,
    BitXor,
    BitAnd,
}

impl AlgoBinOp {
    fn is_commutative(self) -> bool {
        matches!(
            self,
            Self::And
                | Self::Or
                | Self::Eq
                | Self::Ne
                | Self::Add
                | Self::WrappingAdd
                | Self::CheckedAdd
                | Self::SaturatingAdd
                | Self::Mul
                | Self::WrappingMul
                | Self::BitOr
                | Self::BitXor
                | Self::BitAnd
        )
    }

    fn negate_cmp(self) -> Option<Self> {
        match self {
            Self::Eq => Some(Self::Ne),
            Self::Ne => Some(Self::Eq),
            Self::Lt => Some(Self::Ge),
            Self::Ge => Some(Self::Lt),
            Self::Le => Some(Self::Gt),
            Self::Gt => Some(Self::Le),
            _ => None,
        }
    }

    fn flip_cmp(self) -> Option<Self> {
        match self {
            Self::Lt => Some(Self::Gt),
            Self::Gt => Some(Self::Lt),
            Self::Le => Some(Self::Ge),
            Self::Ge => Some(Self::Le),
            _ => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::And => "and",
            Self::Or => "or",
            Self::Eq => "eq",
            Self::Ne => "ne",
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Gt => "gt",
            Self::Ge => "ge",
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::WrappingAdd => "wrapping_add",
            Self::WrappingSub => "wrapping_sub",
            Self::WrappingMul => "wrapping_mul",
            Self::CheckedAdd => "checked_add",
            Self::CheckedSub => "checked_sub",
            Self::SaturatingAdd => "saturating_add",
            Self::SaturatingSub => "saturating_sub",
            Self::BitOr => "bitor",
            Self::BitXor => "bitxor",
            Self::BitAnd => "bitand",
        }
    }
}

/// Compact pure functional expression IR lowered from a Rust `syn::ItemFn`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AlgoExpr {
    /// Alpha-normalized positional function parameter (`$P0`, `$P1`, ...).
    Param(usize),
    /// Alpha-normalized lexical binder (`$B0`, `$B1`, ...) indexed by binder depth.
    Bound(usize),
    /// Unbound path / identifier reference.
    Free(String),
    Lit(AlgoLit),
    Unary(AlgoUnaryOp, Box<AlgoExpr>),
    Binary(AlgoBinOp, Box<AlgoExpr>, Box<AlgoExpr>),
    IterAll {
        iter: Box<AlgoExpr>,
        binder: usize,
        pred: Box<AlgoExpr>,
    },
    IterAny {
        iter: Box<AlgoExpr>,
        binder: usize,
        pred: Box<AlgoExpr>,
    },
    IterFold {
        iter: Box<AlgoExpr>,
        init: Box<AlgoExpr>,
        acc: usize,
        item: usize,
        body: Box<AlgoExpr>,
    },
    Bytes(Box<AlgoExpr>),
    Chars(Box<AlgoExpr>),
    SplitByte {
        input: Box<AlgoExpr>,
        sep: u8,
    },
    Len(Box<AlgoExpr>),
    SliceFirst(Box<AlgoExpr>),
    SliceTail(Box<AlgoExpr>),
    SliceGetTail(Box<AlgoExpr>),
    SliceIndexZero(Box<AlgoExpr>),
    IsAsciiLowerHex(Box<AlgoExpr>),
    IsAsciiHexDigit(Box<AlgoExpr>),
    IsAsciiDigit(Box<AlgoExpr>),
    IsAsciiUppercase(Box<AlgoExpr>),
    IsAsciiLowercase(Box<AlgoExpr>),
    IsAsciiAlphabetic(Box<AlgoExpr>),
    IsAsciiAlphanumeric(Box<AlgoExpr>),
    IsAsciiControl(Box<AlgoExpr>),
    IsAsciiWhitespace(Box<AlgoExpr>),
    IsAsciiGraphic(Box<AlgoExpr>),
    IsAsciiPunctuation(Box<AlgoExpr>),
    ByteSetContains {
        needle: Box<AlgoExpr>,
        bytes: Vec<u8>,
    },
    Contains(Box<AlgoExpr>, Box<AlgoExpr>),
    IntTryFrom {
        target: String,
        value: Box<AlgoExpr>,
    },
    ResultOk(Box<AlgoExpr>),
    MapOr {
        scrut: Box<AlgoExpr>,
        default: Box<AlgoExpr>,
        binder: usize,
        body: Box<AlgoExpr>,
    },
    OptionIsSomeAnd {
        opt: Box<AlgoExpr>,
        binder: usize,
        pred: Box<AlgoExpr>,
    },
    OptionUnwrapOr {
        opt: Box<AlgoExpr>,
        default: Box<AlgoExpr>,
    },
    StripPrefix(Box<AlgoExpr>, Box<AlgoExpr>),
    Field(Box<AlgoExpr>, String),
    Struct {
        name: String,
        fields: Vec<(String, AlgoExpr)>,
    },
    If {
        cond: Box<AlgoExpr>,
        then_e: Box<AlgoExpr>,
        else_e: Box<AlgoExpr>,
    },
    Call {
        callee: String,
        args: Vec<AlgoExpr>,
    },
}

impl AlgoExpr {
    /// Count the number of AST nodes in this expression.
    pub fn node_count(&self) -> usize {
        match self {
            Self::Param(_) | Self::Bound(_) | Self::Free(_) | Self::Lit(_) => 1,
            Self::Unary(_, a)
            | Self::Bytes(a)
            | Self::Chars(a)
            | Self::SplitByte { input: a, .. }
            | Self::Len(a)
            | Self::SliceFirst(a)
            | Self::SliceTail(a)
            | Self::SliceGetTail(a)
            | Self::SliceIndexZero(a)
            | Self::IsAsciiLowerHex(a)
            | Self::IsAsciiHexDigit(a)
            | Self::IsAsciiDigit(a)
            | Self::IsAsciiUppercase(a)
            | Self::IsAsciiLowercase(a)
            | Self::IsAsciiAlphabetic(a)
            | Self::IsAsciiAlphanumeric(a)
            | Self::IsAsciiControl(a)
            | Self::IsAsciiWhitespace(a)
            | Self::IsAsciiGraphic(a)
            | Self::IsAsciiPunctuation(a)
            | Self::ByteSetContains { needle: a, .. }
            | Self::IntTryFrom { value: a, .. }
            | Self::ResultOk(a)
            | Self::Field(a, _) => 1 + a.node_count(),
            Self::Binary(_, a, b)
            | Self::Contains(a, b)
            | Self::OptionUnwrapOr { opt: a, default: b }
            | Self::StripPrefix(a, b) => 1 + a.node_count() + b.node_count(),
            Self::IterAll { iter, pred, .. }
            | Self::IterAny { iter, pred, .. }
            | Self::OptionIsSomeAnd {
                opt: iter, pred, ..
            } => 1 + iter.node_count() + pred.node_count(),
            Self::MapOr {
                scrut,
                default,
                body,
                ..
            } => 1 + scrut.node_count() + default.node_count() + body.node_count(),
            Self::IterFold {
                iter, init, body, ..
            } => 1 + iter.node_count() + init.node_count() + body.node_count(),
            Self::If {
                cond,
                then_e,
                else_e,
            } => 1 + cond.node_count() + then_e.node_count() + else_e.node_count(),
            Self::Struct { fields, .. } => {
                1 + fields.iter().map(|(_, v)| v.node_count()).sum::<usize>()
            }
            Self::Call { args, .. } => 1 + args.iter().map(Self::node_count).sum::<usize>(),
        }
    }

    fn substitute_params(&self, param_args: &[AlgoExpr], depth_shift: usize) -> Option<AlgoExpr> {
        let mut budget = MAX_LOWER_NODES;
        self.substitute_params_inner(param_args, depth_shift, &mut budget)
    }

    fn substitute_params_inner(
        &self,
        param_args: &[AlgoExpr],
        depth_shift: usize,
        budget: &mut usize,
    ) -> Option<AlgoExpr> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        Some(match self {
            Self::Param(idx) => param_args.get(*idx)?.clone(),
            Self::Bound(d) => Self::Bound(*d + depth_shift),
            Self::Free(s) => Self::Free(s.clone()),
            Self::Lit(l) => Self::Lit(l.clone()),
            Self::Unary(op, a) => Self::Unary(
                *op,
                Box::new(a.substitute_params_inner(param_args, depth_shift, budget)?),
            ),
            Self::Binary(op, a, b) => Self::Binary(
                *op,
                Box::new(a.substitute_params_inner(param_args, depth_shift, budget)?),
                Box::new(b.substitute_params_inner(param_args, depth_shift, budget)?),
            ),
            Self::IterAll { iter, binder, pred } => Self::IterAll {
                iter: Box::new(iter.substitute_params_inner(param_args, depth_shift, budget)?),
                binder: *binder + depth_shift,
                pred: Box::new(pred.substitute_params_inner(param_args, depth_shift, budget)?),
            },
            Self::IterAny { iter, binder, pred } => Self::IterAny {
                iter: Box::new(iter.substitute_params_inner(param_args, depth_shift, budget)?),
                binder: *binder + depth_shift,
                pred: Box::new(pred.substitute_params_inner(param_args, depth_shift, budget)?),
            },
            Self::IterFold {
                iter,
                init,
                acc,
                item,
                body,
            } => Self::IterFold {
                iter: Box::new(iter.substitute_params_inner(param_args, depth_shift, budget)?),
                init: Box::new(init.substitute_params_inner(param_args, depth_shift, budget)?),
                acc: *acc + depth_shift,
                item: *item + depth_shift,
                body: Box::new(body.substitute_params_inner(param_args, depth_shift, budget)?),
            },
            Self::Bytes(a) => Self::Bytes(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::Chars(a) => Self::Chars(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::SplitByte { input, sep } => Self::SplitByte {
                input: Box::new(input.substitute_params_inner(param_args, depth_shift, budget)?),
                sep: *sep,
            },
            Self::Len(a) => Self::Len(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::SliceFirst(a) => Self::SliceFirst(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::SliceTail(a) => Self::SliceTail(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::SliceGetTail(a) => Self::SliceGetTail(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::SliceIndexZero(a) => Self::SliceIndexZero(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::IsAsciiLowerHex(a) => Self::IsAsciiLowerHex(Box::new(
                a.substitute_params_inner(param_args, depth_shift, budget)?,
            )),
            Self::IsAsciiHexDigit(a) => Self::IsAsciiHexDigit(Box::new(
                a.substitute_params_inner(param_args, depth_shift, budget)?,
            )),
            Self::IsAsciiDigit(a) => Self::IsAsciiDigit(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::IsAsciiUppercase(a) => Self::IsAsciiUppercase(Box::new(
                a.substitute_params_inner(param_args, depth_shift, budget)?,
            )),
            Self::IsAsciiLowercase(a) => Self::IsAsciiLowercase(Box::new(
                a.substitute_params_inner(param_args, depth_shift, budget)?,
            )),
            Self::IsAsciiAlphabetic(a) => Self::IsAsciiAlphabetic(Box::new(
                a.substitute_params_inner(param_args, depth_shift, budget)?,
            )),
            Self::IsAsciiAlphanumeric(a) => Self::IsAsciiAlphanumeric(Box::new(
                a.substitute_params_inner(param_args, depth_shift, budget)?,
            )),
            Self::IsAsciiControl(a) => Self::IsAsciiControl(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::IsAsciiWhitespace(a) => Self::IsAsciiWhitespace(Box::new(
                a.substitute_params_inner(param_args, depth_shift, budget)?,
            )),
            Self::IsAsciiGraphic(a) => Self::IsAsciiGraphic(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::IsAsciiPunctuation(a) => Self::IsAsciiPunctuation(Box::new(
                a.substitute_params_inner(param_args, depth_shift, budget)?,
            )),
            Self::ByteSetContains { needle, bytes } => Self::ByteSetContains {
                needle: Box::new(needle.substitute_params_inner(
                    param_args,
                    depth_shift,
                    budget,
                )?),
                bytes: bytes.clone(),
            },
            Self::Contains(a, b) => Self::Contains(
                Box::new(a.substitute_params_inner(param_args, depth_shift, budget)?),
                Box::new(b.substitute_params_inner(param_args, depth_shift, budget)?),
            ),
            Self::IntTryFrom { target, value } => Self::IntTryFrom {
                target: target.clone(),
                value: Box::new(value.substitute_params_inner(param_args, depth_shift, budget)?),
            },
            Self::ResultOk(a) => Self::ResultOk(Box::new(a.substitute_params_inner(
                param_args,
                depth_shift,
                budget,
            )?)),
            Self::MapOr {
                scrut,
                default,
                binder,
                body,
            } => Self::MapOr {
                scrut: Box::new(scrut.substitute_params_inner(param_args, depth_shift, budget)?),
                default: Box::new(default.substitute_params_inner(
                    param_args,
                    depth_shift,
                    budget,
                )?),
                binder: *binder + depth_shift,
                body: Box::new(body.substitute_params_inner(param_args, depth_shift, budget)?),
            },
            Self::OptionIsSomeAnd { opt, binder, pred } => Self::OptionIsSomeAnd {
                opt: Box::new(opt.substitute_params_inner(param_args, depth_shift, budget)?),
                binder: *binder + depth_shift,
                pred: Box::new(pred.substitute_params_inner(param_args, depth_shift, budget)?),
            },
            Self::OptionUnwrapOr { opt, default } => Self::OptionUnwrapOr {
                opt: Box::new(opt.substitute_params_inner(param_args, depth_shift, budget)?),
                default: Box::new(default.substitute_params_inner(
                    param_args,
                    depth_shift,
                    budget,
                )?),
            },
            Self::StripPrefix(a, b) => Self::StripPrefix(
                Box::new(a.substitute_params_inner(param_args, depth_shift, budget)?),
                Box::new(b.substitute_params_inner(param_args, depth_shift, budget)?),
            ),
            Self::Field(a, name) => Self::Field(
                Box::new(a.substitute_params_inner(param_args, depth_shift, budget)?),
                name.clone(),
            ),
            Self::Struct { name, fields } => {
                let mut new_fields = Vec::with_capacity(fields.len());
                for (fname, fexpr) in fields {
                    new_fields.push((
                        fname.clone(),
                        fexpr.substitute_params_inner(param_args, depth_shift, budget)?,
                    ));
                }
                Self::Struct {
                    name: name.clone(),
                    fields: new_fields,
                }
            }
            Self::If {
                cond,
                then_e,
                else_e,
            } => Self::If {
                cond: Box::new(cond.substitute_params_inner(param_args, depth_shift, budget)?),
                then_e: Box::new(then_e.substitute_params_inner(
                    param_args,
                    depth_shift,
                    budget,
                )?),
                else_e: Box::new(else_e.substitute_params_inner(
                    param_args,
                    depth_shift,
                    budget,
                )?),
            },
            Self::Call { callee, args } => {
                let mut new_args = Vec::with_capacity(args.len());
                for arg in args {
                    new_args.push(arg.substitute_params_inner(param_args, depth_shift, budget)?);
                }
                Self::Call {
                    callee: callee.clone(),
                    args: new_args,
                }
            }
        })
    }
}

// ---------------------------------------------------------------------------
// Lowering: syn::ItemFn -> AlgoExpr
// ---------------------------------------------------------------------------

struct LowerEnv<'h> {
    /// Active lexical bindings: name -> lowered expression.
    scopes: Vec<BTreeMap<String, AlgoExpr>>,
    /// Variables provably non-empty (`len >= 1`) in the current control-flow path.
    nonempty_vars: BTreeSet<String>,
    /// Current binder nesting depth (for alpha- and commutation-invariant `$B<depth>`).
    binder_depth: usize,
    /// Node budget counter to prevent exponential expansion.
    nodes: usize,
    /// Optional table of pure same-file helper functions: name -> (param_count, body_ir).
    helpers: &'h BTreeMap<String, (usize, AlgoExpr)>,
    /// Enclosing `impl` type name when lowering a desugared inherent method.
    self_type: Option<&'h str>,
    /// Remaining inline depth for helper calls.
    inline_depth: usize,
}

impl<'h> LowerEnv<'h> {
    fn new(helpers: &'h BTreeMap<String, (usize, AlgoExpr)>, self_type: Option<&'h str>) -> Self {
        Self {
            scopes: vec![BTreeMap::new()],
            nonempty_vars: BTreeSet::new(),
            binder_depth: 0,
            nodes: 0,
            helpers,
            self_type,
            inline_depth: MAX_HELPER_INLINE_DEPTH,
        }
    }

    fn is_guarded_nonempty(&self, expr: &syn::Expr) -> bool {
        expr_seq_base_ident(expr).is_some_and(|name| self.nonempty_vars.contains(&name))
    }

    fn with_extra_nonempty<T, F>(&mut self, extra: &BTreeSet<String>, f: F) -> T
    where
        F: FnOnce(&mut Self) -> T,
    {
        if extra.is_empty() {
            return f(self);
        }
        let saved = self.nonempty_vars.clone();
        self.nonempty_vars.extend(extra.iter().cloned());
        let res = f(self);
        self.nonempty_vars = saved;
        res
    }

    fn charge(&mut self, count: usize) -> Option<()> {
        self.nodes = self.nodes.saturating_add(count);
        if self.nodes > MAX_LOWER_NODES {
            None
        } else {
            Some(())
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind(&mut self, name: String, expr: AlgoExpr) {
        let prefix = format!("{name}.");
        self.nonempty_vars
            .retain(|k| k != &name && !k.starts_with(&prefix));
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, expr);
        }
    }

    fn lookup(&self, name: &str) -> Option<&AlgoExpr> {
        for scope in self.scopes.iter().rev() {
            if let Some(expr) = scope.get(name) {
                return Some(expr);
            }
        }
        None
    }
}

fn is_test_attr(attr: &syn::Attribute) -> bool {
    if attr.path().is_ident("test") {
        return true;
    }
    if attr.path().is_ident("cfg") {
        let mut is_test = false;
        let _ = attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("test") {
                is_test = true;
            }
            Ok(())
        });
        return is_test;
    }
    false
}

fn contains_unsafe(item_fn: &syn::ItemFn) -> bool {
    struct UnsafeFinder {
        found: bool,
    }
    impl<'ast> Visit<'ast> for UnsafeFinder {
        fn visit_expr_unsafe(&mut self, _: &'ast syn::ExprUnsafe) {
            self.found = true;
        }
        fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
            if node.sig.unsafety.is_some() {
                self.found = true;
                return;
            }
            syn::visit::visit_item_fn(self, node);
        }
    }
    let mut finder = UnsafeFinder { found: false };
    finder.visit_item_fn(item_fn);
    finder.found
}

fn simple_pat_ident(pat: &syn::Pat) -> Option<String> {
    match pat {
        syn::Pat::Ident(pi) if pi.subpat.is_none() => Some(pi.ident.to_string()),
        syn::Pat::Reference(pr) => simple_pat_ident(&pr.pat),
        syn::Pat::Paren(pp) => simple_pat_ident(&pp.pat),
        syn::Pat::Type(pt) => simple_pat_ident(&pt.pat),
        _ => None,
    }
}

fn pat_is_mut_ident(pat: &syn::Pat) -> Option<String> {
    match pat {
        syn::Pat::Ident(pi) if pi.mutability.is_some() && pi.subpat.is_none() => {
            Some(pi.ident.to_string())
        }
        syn::Pat::Type(pt) => pat_is_mut_ident(&pt.pat),
        _ => None,
    }
}

fn strip_parens_and_refs(mut expr: &syn::Expr) -> &syn::Expr {
    loop {
        match expr {
            syn::Expr::Paren(p) if p.attrs.is_empty() => expr = &p.expr,
            syn::Expr::Group(g) if g.attrs.is_empty() => expr = &g.expr,
            syn::Expr::Reference(r) if r.attrs.is_empty() && r.mutability.is_none() => {
                expr = &r.expr
            }
            syn::Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Deref(_)) => {
                expr = &u.expr
            }
            _ => return expr,
        }
    }
}

/// Lower a pure, non-test `syn::ItemFn` into [`AlgoExpr`], returning `None` if the function
/// uses unsupported constructs (unsafe, async, unsupported macros, side effects, etc.).
pub fn lower_item_fn(item_fn: &syn::ItemFn) -> Option<AlgoExpr> {
    let empty_helpers = BTreeMap::new();
    let empty_consts = PrimitiveConstMap::new();
    lower_item_fn_with_context(item_fn, &empty_helpers, &empty_consts, None)
}

fn lower_item_fn_with_context(
    item_fn: &syn::ItemFn,
    helpers: &BTreeMap<String, (usize, AlgoExpr)>,
    consts: &PrimitiveConstMap,
    self_type: Option<&str>,
) -> Option<AlgoExpr> {
    if item_fn.attrs.iter().any(is_test_attr) {
        return None;
    }
    let sig = &item_fn.sig;
    if sig.unsafety.is_some()
        || sig.asyncness.is_some()
        || sig.variadic.is_some()
        || sig.abi.is_some()
        || contains_unsafe(item_fn)
    {
        return None;
    }

    // Clone and run `vein-core`'s semantic canonicalizer so all module-local primitive
    // constants and ASCII lower-hex predicate idioms normalize before lowering.
    let mut block = (*item_fn.block).clone();
    let const_scope = PrimitiveConstScope::new(consts.clone());
    let pattern_consts = ConstScope::default();
    canonicalize_fn_block(sig, &mut block, &const_scope, &pattern_consts);

    let mut env = LowerEnv::new(helpers, self_type);
    for (idx, input) in sig.inputs.iter().enumerate() {
        let syn::FnArg::Typed(pat_ty) = input else {
            return None;
        };
        let name = simple_pat_ident(&pat_ty.pat)?;
        env.bind(name, AlgoExpr::Param(idx));
    }

    lower_stmts(&block.stmts, &mut env)
}

fn lower_stmts(stmts: &[syn::Stmt], env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    if stmts.is_empty() {
        return None;
    }
    if stmts.len() == 1 {
        return lower_tail_stmt(&stmts[0], env);
    }

    let first = &stmts[0];
    let rest = &stmts[1..];

    // 1. Local `let` binding (including mutable accumulator fold and `let Some(v) / Ok(v) = ... else { ... }`).
    if let syn::Stmt::Local(local) = first {
        let init = local.init.as_ref()?;

        if let Some((_, diverge)) = &init.diverge {
            return lower_let_else(local, &init.expr, diverge, rest, env);
        }

        // Mutable accumulator fold:
        // `let mut acc = INIT; for item in iter { acc = OP(acc, item); } rest`
        if let Some(acc_name) = pat_is_mut_ident(&local.pat)
            && let Some(syn::Stmt::Expr(syn::Expr::ForLoop(for_loop), _)) = rest.first()
            && let Some(fold_expr) = try_lower_fold_loop(&acc_name, &init.expr, for_loop, env)
        {
            let saved_nonempty = env.nonempty_vars.clone();
            env.push_scope();
            env.bind(acc_name, fold_expr);
            let res = lower_stmts(&rest[1..], env);
            env.pop_scope();
            env.nonempty_vars = saved_nonempty;
            return res;
        }

        // Single-field tuple struct irrefutable destructuring: `let Wrapper(x) = init; rest`
        if let Some(inner_name) = extract_newtype_pat_ident(&local.pat) {
            let init_expr = lower_expr(&init.expr, env)?;
            let field_expr = AlgoExpr::Field(Box::new(init_expr), "0".to_owned());
            let saved_nonempty = env.nonempty_vars.clone();
            env.push_scope();
            env.bind(inner_name, field_expr);
            let res = lower_stmts(rest, env);
            env.pop_scope();
            env.nonempty_vars = saved_nonempty;
            return res;
        }

        // Immutable pure `let x = init; rest`
        let name = simple_pat_ident(&local.pat)?;
        let init_is_nonempty = env.is_guarded_nonempty(&init.expr);
        let init_expr = lower_expr(&init.expr, env)?;
        let saved_nonempty = env.nonempty_vars.clone();
        env.push_scope();
        env.bind(name.clone(), init_expr);
        if init_is_nonempty {
            env.nonempty_vars.insert(name);
        }
        let res = lower_stmts(rest, env);
        env.pop_scope();
        env.nonempty_vars = saved_nonempty;
        return res;
    }

    // 2. Early-return guard: `if cond { return ...; } rest`
    if let syn::Stmt::Expr(syn::Expr::If(expr_if), _) = first
        && expr_if.else_branch.is_none()
        && let Some(ret_expr) = extract_single_return_from_block(&expr_if.then_branch)
    {
        let cond = lower_expr(&expr_if.cond, env)?;
        let mut then_nonempty = BTreeSet::new();
        collect_nonempty_vars_from_cond(&expr_if.cond, true, &mut then_nonempty);
        let ret_val = env.with_extra_nonempty(&then_nonempty, |e| lower_expr(ret_expr, e))?;
        let mut rest_nonempty = BTreeSet::new();
        collect_nonempty_vars_from_cond(&expr_if.cond, false, &mut rest_nonempty);
        let tail = env.with_extra_nonempty(&rest_nonempty, |e| lower_stmts(rest, e))?;
        env.charge(2)?;
        return Some(match ret_val {
            AlgoExpr::Lit(AlgoLit::Bool(false)) => AlgoExpr::Binary(
                AlgoBinOp::And,
                Box::new(AlgoExpr::Unary(AlgoUnaryOp::Not, Box::new(cond))),
                Box::new(tail),
            ),
            AlgoExpr::Lit(AlgoLit::Bool(true)) => {
                AlgoExpr::Binary(AlgoBinOp::Or, Box::new(cond), Box::new(tail))
            }
            other => AlgoExpr::If {
                cond: Box::new(cond),
                then_e: Box::new(other),
                else_e: Box::new(tail),
            },
        });
    }

    // 3. Early-return `for` loop:
    //    `for b in iter { if !P(b) { return false; } } true` -> `IterAll(iter, b, P(b))`
    //    `for b in iter { if P(b) { return true; } } false`  -> `IterAny(iter, b, P(b))`
    if let syn::Stmt::Expr(syn::Expr::ForLoop(for_loop), _) = first
        && let Some(loop_expr) = try_lower_early_return_for_loop(for_loop, rest, env)
    {
        return Some(loop_expr);
    }

    None
}

fn lower_tail_stmt(stmt: &syn::Stmt, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    match stmt {
        syn::Stmt::Expr(syn::Expr::Return(ret), _) => lower_expr(ret.expr.as_deref()?, env),
        syn::Stmt::Expr(expr, None) => lower_expr(expr, env),
        _ => None,
    }
}

fn lower_let_else(
    local: &syn::Local,
    scrutinee: &syn::Expr,
    diverge: &syn::Expr,
    rest: &[syn::Stmt],
    env: &mut LowerEnv<'_>,
) -> Option<AlgoExpr> {
    let some_binder = extract_some_or_ok_pat_ident(&local.pat)?;
    let diverge_ret = match diverge {
        syn::Expr::Block(eb) => extract_single_return_from_block(&eb.block)?,
        syn::Expr::Return(r) => r.expr.as_deref()?,
        _ => return None,
    };
    let opt_expr = lower_expr(scrutinee, env)?;
    let default_expr = lower_expr(diverge_ret, env)?;
    let binder_id = env.binder_depth;
    let saved_nonempty = env.nonempty_vars.clone();
    env.binder_depth += 1;
    env.push_scope();
    env.bind(some_binder, AlgoExpr::Bound(binder_id));
    let body_expr = lower_stmts(rest, env);
    env.pop_scope();
    env.binder_depth -= 1;
    env.nonempty_vars = saved_nonempty;
    let body_expr = body_expr?;
    env.charge(1)?;

    Some(build_map_or_expr(
        opt_expr,
        default_expr,
        binder_id,
        body_expr,
    ))
}

fn build_map_or_expr(
    scrut: AlgoExpr,
    default: AlgoExpr,
    binder: usize,
    body: AlgoExpr,
) -> AlgoExpr {
    if default == AlgoExpr::Lit(AlgoLit::Bool(false)) {
        return AlgoExpr::OptionIsSomeAnd {
            opt: Box::new(scrut),
            binder,
            pred: Box::new(body),
        };
    }
    if body == AlgoExpr::Bound(binder) {
        return AlgoExpr::OptionUnwrapOr {
            opt: Box::new(scrut),
            default: Box::new(default),
        };
    }
    AlgoExpr::MapOr {
        scrut: Box::new(scrut),
        default: Box::new(default),
        binder,
        body: Box::new(body),
    }
}

pub(crate) fn extract_single_return_from_block(block: &syn::Block) -> Option<&syn::Expr> {
    if block.stmts.len() != 1 {
        return None;
    }
    match &block.stmts[0] {
        syn::Stmt::Expr(syn::Expr::Return(ret), _) => ret.expr.as_deref(),
        _ => None,
    }
}

fn try_lower_early_return_for_loop(
    for_loop: &syn::ExprForLoop,
    rest: &[syn::Stmt],
    env: &mut LowerEnv<'_>,
) -> Option<AlgoExpr> {
    if for_loop.label.is_some() || for_loop.body.stmts.is_empty() {
        return None;
    }
    let mut guard_conds: Vec<&syn::Expr> = Vec::with_capacity(for_loop.body.stmts.len());
    let mut expected_ret_lit: Option<bool> = None;
    for stmt in &for_loop.body.stmts {
        let syn::Stmt::Expr(syn::Expr::If(inner_if), _) = stmt else {
            return None;
        };
        if inner_if.else_branch.is_some() {
            return None;
        }
        let ret_expr = extract_single_return_from_block(&inner_if.then_branch)?;
        let ret_lit = match strip_parens_and_refs(ret_expr) {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Bool(b),
                ..
            }) => b.value,
            _ => return None,
        };
        if let Some(prev) = expected_ret_lit {
            if prev != ret_lit {
                return None;
            }
        } else {
            expected_ret_lit = Some(ret_lit);
        }
        guard_conds.push(&inner_if.cond);
    }
    let ret_lit = expected_ret_lit?;

    let item_name = simple_pat_ident(&for_loop.pat)?;
    let iter_expr = lower_iter_expr(&for_loop.expr, env)?;

    let binder_id = env.binder_depth;
    let saved_nonempty = env.nonempty_vars.clone();
    env.binder_depth += 1;
    env.push_scope();
    env.bind(item_name, AlgoExpr::Bound(binder_id));
    let mut cond_acc: Option<AlgoExpr> = None;
    let mut ok = true;
    for gc in guard_conds {
        let Some(c) = lower_expr(gc, env) else {
            ok = false;
            break;
        };
        let mut extra_ne = BTreeSet::new();
        collect_nonempty_vars_from_cond(gc, false, &mut extra_ne);
        env.nonempty_vars.extend(extra_ne);
        cond_acc = Some(match cond_acc {
            None => c,
            Some(prev) => AlgoExpr::Binary(AlgoBinOp::Or, Box::new(prev), Box::new(c)),
        });
    }
    env.pop_scope();
    env.binder_depth -= 1;
    env.nonempty_vars = saved_nonempty;
    if !ok {
        return None;
    }
    let cond_expr = cond_acc?;

    let tail_expr = lower_stmts(rest, env)?;
    env.charge(2)?;

    if !ret_lit {
        // `for x in iter { if cond { return false; } } tail`
        let all_expr = build_iter_pred_expr(
            true,
            iter_expr,
            binder_id,
            AlgoExpr::Unary(AlgoUnaryOp::Not, Box::new(cond_expr)),
        );
        if tail_expr == AlgoExpr::Lit(AlgoLit::Bool(true)) {
            Some(all_expr)
        } else {
            Some(AlgoExpr::Binary(
                AlgoBinOp::And,
                Box::new(all_expr),
                Box::new(tail_expr),
            ))
        }
    } else {
        // `for x in iter { if cond { return true; } } tail`
        let any_expr = build_iter_pred_expr(false, iter_expr, binder_id, cond_expr);
        if tail_expr == AlgoExpr::Lit(AlgoLit::Bool(false)) {
            Some(any_expr)
        } else {
            Some(AlgoExpr::Binary(
                AlgoBinOp::Or,
                Box::new(any_expr),
                Box::new(tail_expr),
            ))
        }
    }
}

fn try_lower_fold_loop(
    acc_name: &str,
    init_syn: &syn::Expr,
    for_loop: &syn::ExprForLoop,
    env: &mut LowerEnv<'_>,
) -> Option<AlgoExpr> {
    if for_loop.label.is_some() || for_loop.body.stmts.len() != 1 {
        return None;
    }
    let item_name = simple_pat_ident(&for_loop.pat)?;
    let init_expr = lower_expr(init_syn, env)?;
    let iter_expr = lower_iter_expr(&for_loop.expr, env)?;

    let acc_binder = env.binder_depth;
    let item_binder = env.binder_depth + 1;
    let saved_nonempty = env.nonempty_vars.clone();
    env.binder_depth += 2;
    env.push_scope();
    env.bind(acc_name.to_owned(), AlgoExpr::Bound(acc_binder));
    env.bind(item_name, AlgoExpr::Bound(item_binder));

    let body_expr = match &for_loop.body.stmts[0] {
        syn::Stmt::Expr(syn::Expr::Assign(assign), _) => {
            if is_ident_expr(&assign.left, acc_name) {
                lower_expr(&assign.right, env)
            } else {
                None
            }
        }
        syn::Stmt::Expr(syn::Expr::Binary(bin), _) => {
            if is_ident_expr(&bin.left, acc_name) {
                compound_assign_op(&bin.op).and_then(|op| {
                    let rhs = lower_expr(&bin.right, env)?;
                    Some(AlgoExpr::Binary(
                        op,
                        Box::new(AlgoExpr::Bound(acc_binder)),
                        Box::new(rhs),
                    ))
                })
            } else {
                None
            }
        }
        _ => None,
    };

    env.pop_scope();
    env.binder_depth -= 2;
    env.nonempty_vars = saved_nonempty;
    let body_expr = body_expr?;
    env.charge(1)?;

    Some(AlgoExpr::IterFold {
        iter: Box::new(iter_expr),
        init: Box::new(init_expr),
        acc: acc_binder,
        item: item_binder,
        body: Box::new(body_expr),
    })
}

fn is_ident_expr(expr: &syn::Expr, name: &str) -> bool {
    matches!(
        strip_parens_and_refs(expr),
        syn::Expr::Path(ep) if ep.qself.is_none() && ep.path.is_ident(name)
    )
}

fn compound_assign_op(op: &syn::BinOp) -> Option<AlgoBinOp> {
    match op {
        syn::BinOp::AddAssign(_) => Some(AlgoBinOp::Add),
        syn::BinOp::SubAssign(_) => Some(AlgoBinOp::Sub),
        syn::BinOp::MulAssign(_) => Some(AlgoBinOp::Mul),
        syn::BinOp::BitOrAssign(_) => Some(AlgoBinOp::BitOr),
        syn::BinOp::BitXorAssign(_) => Some(AlgoBinOp::BitXor),
        syn::BinOp::BitAndAssign(_) => Some(AlgoBinOp::BitAnd),
        _ => None,
    }
}

/// Lower an iterator receiver expression, transparently stripping `.iter()`, `.into_iter()`,
/// `.copied()`, `.cloned()`, normalizing `.as_bytes()` to `Bytes`, and recognizing single-ASCII
/// `s.split('/')`.
fn lower_iter_expr(expr: &syn::Expr, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let expr = strip_parens_and_refs(expr);
    if let syn::Expr::MethodCall(mc) = expr
        && mc.turbofish.is_none()
    {
        if mc.method == "split" && mc.args.len() == 1 {
            if let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Char(lc),
                ..
            }) = strip_parens_and_refs(&mc.args[0])
                && lc.value().is_ascii()
            {
                let inner = lower_expr(&mc.receiver, env)?;
                env.charge(1)?;
                return Some(AlgoExpr::SplitByte {
                    input: Box::new(inner),
                    sep: lc.value() as u8,
                });
            }
            return None;
        }
        if mc.args.is_empty() {
            match mc.method.to_string().as_str() {
                "iter" | "into_iter" | "copied" | "cloned" => {
                    return lower_iter_expr(&mc.receiver, env);
                }
                "bytes" | "as_bytes" => {
                    let inner = lower_expr(&mc.receiver, env)?;
                    env.charge(1)?;
                    return Some(AlgoExpr::Bytes(Box::new(inner)));
                }
                "chars" => {
                    let inner = lower_expr(&mc.receiver, env)?;
                    env.charge(1)?;
                    return Some(AlgoExpr::Chars(Box::new(inner)));
                }
                _ => {}
            }
        }
    }
    lower_expr(expr, env)
}

fn lower_expr(expr: &syn::Expr, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let expr = strip_parens_and_refs(expr);
    env.charge(1)?;

    match expr {
        syn::Expr::Block(eb) if eb.label.is_none() => {
            let saved_nonempty = env.nonempty_vars.clone();
            let res = lower_stmts(&eb.block.stmts, env);
            env.nonempty_vars = saved_nonempty;
            res
        }
        syn::Expr::Lit(el) => lower_lit(&el.lit),
        syn::Expr::Tuple(et) if et.elems.is_empty() => Some(AlgoExpr::Lit(AlgoLit::Unit)),
        syn::Expr::Field(ef) => {
            let base = lower_expr(&ef.base, env)?;
            let field_name = match &ef.member {
                syn::Member::Named(id) => id.to_string(),
                syn::Member::Unnamed(idx) => idx.index.to_string(),
            };
            Some(AlgoExpr::Field(Box::new(base), field_name))
        }
        syn::Expr::Index(ei) => {
            // Strictly fail closed unless the slice variable is guarded by non-emptiness.
            if !env.is_guarded_nonempty(&ei.expr) {
                return None;
            }
            let base = lower_expr(&ei.expr, env)?;
            match strip_parens_and_refs(&ei.index) {
                syn::Expr::Range(er)
                    if matches!(er.limits, syn::RangeLimits::HalfOpen(_)) && er.end.is_none() =>
                {
                    match er.start.as_deref().and_then(expr_nonneg_int_lit)? {
                        0 => Some(base),
                        1 => Some(AlgoExpr::SliceTail(Box::new(base))),
                        _ => None,
                    }
                }
                other if expr_nonneg_int_lit(other) == Some(0) => {
                    Some(AlgoExpr::SliceIndexZero(Box::new(base)))
                }
                _ => None,
            }
        }
        syn::Expr::Path(ep) if ep.qself.is_none() => {
            if let Some(ident) = ep.path.get_ident() {
                let name = ident.to_string();
                if let Some(bound) = env.lookup(&name) {
                    let cloned = bound.clone();
                    env.charge(cloned.node_count())?;
                    return Some(cloned);
                }
                return Some(AlgoExpr::Free(name));
            }
            let rendered = ep
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            Some(AlgoExpr::Free(rendered))
        }
        syn::Expr::Unary(u) => {
            let op = match u.op {
                syn::UnOp::Not(_) => AlgoUnaryOp::Not,
                syn::UnOp::Neg(_) => AlgoUnaryOp::Neg,
                _ => return None,
            };
            let inner = lower_expr(&u.expr, env)?;
            Some(AlgoExpr::Unary(op, Box::new(inner)))
        }
        syn::Expr::Binary(b) => {
            let op = match b.op {
                syn::BinOp::And(_) => AlgoBinOp::And,
                syn::BinOp::Or(_) => AlgoBinOp::Or,
                syn::BinOp::Eq(_) => AlgoBinOp::Eq,
                syn::BinOp::Ne(_) => AlgoBinOp::Ne,
                syn::BinOp::Lt(_) => AlgoBinOp::Lt,
                syn::BinOp::Le(_) => AlgoBinOp::Le,
                syn::BinOp::Gt(_) => AlgoBinOp::Gt,
                syn::BinOp::Ge(_) => AlgoBinOp::Ge,
                syn::BinOp::Add(_) => AlgoBinOp::Add,
                syn::BinOp::Sub(_) => AlgoBinOp::Sub,
                syn::BinOp::Mul(_) => AlgoBinOp::Mul,
                syn::BinOp::BitOr(_) => AlgoBinOp::BitOr,
                syn::BinOp::BitXor(_) => AlgoBinOp::BitXor,
                syn::BinOp::BitAnd(_) => AlgoBinOp::BitAnd,
                _ => return None,
            };
            let lhs = lower_expr(&b.left, env)?;
            let rhs = if matches!(op, AlgoBinOp::And | AlgoBinOp::Or) {
                let mut rhs_nonempty = BTreeSet::new();
                collect_nonempty_vars_from_cond(&b.left, op == AlgoBinOp::And, &mut rhs_nonempty);
                env.with_extra_nonempty(&rhs_nonempty, |e| lower_expr(&b.right, e))?
            } else {
                lower_expr(&b.right, env)?
            };
            Some(AlgoExpr::Binary(op, Box::new(lhs), Box::new(rhs)))
        }
        syn::Expr::If(ei) => lower_if_expr(ei, env),
        syn::Expr::Match(em) => lower_match_expr(em, env),
        syn::Expr::MethodCall(mc) => lower_method_call(mc, env),
        syn::Expr::Call(ec) => lower_call_expr(ec, env),
        syn::Expr::Struct(es) => lower_struct_expr(es, env),
        syn::Expr::Macro(em) => lower_macro_expr(em, env),
        _ => None,
    }
}

fn lower_struct_expr(es: &syn::ExprStruct, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    if es.qself.is_some() || es.rest.is_some() {
        return None;
    }
    let name = es
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::");
    let mut fields: BTreeMap<String, AlgoExpr> = BTreeMap::new();
    for fval in &es.fields {
        let syn::Member::Named(id) = &fval.member else {
            return None;
        };
        let fname = id.to_string();
        let fexpr = lower_expr(&fval.expr, env)?;
        if fields.insert(fname, fexpr).is_some() {
            return None;
        }
    }
    Some(AlgoExpr::Struct {
        name,
        fields: fields.into_iter().collect(),
    })
}

fn lower_lit(lit: &syn::Lit) -> Option<AlgoExpr> {
    match lit {
        syn::Lit::Bool(b) => Some(AlgoExpr::Lit(AlgoLit::Bool(b.value))),
        syn::Lit::Int(i) => Some(AlgoExpr::Lit(AlgoLit::Int(i.base10_parse::<i128>().ok()?))),
        syn::Lit::Char(c) => Some(AlgoExpr::Lit(AlgoLit::Char(c.value()))),
        syn::Lit::Byte(b) => Some(AlgoExpr::Lit(AlgoLit::Byte(b.value()))),
        syn::Lit::Str(s) => Some(AlgoExpr::Lit(AlgoLit::Str(s.value()))),
        syn::Lit::ByteStr(bs) => Some(AlgoExpr::Lit(AlgoLit::ByteStr(bs.value()))),
        _ => None,
    }
}

fn lower_if_expr(ei: &syn::ExprIf, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let (_, else_syn) = ei.else_branch.as_ref()?;

    // `if let Some(v) | Ok(v) = scrut { body } else { default }`
    if let syn::Expr::Let(el) = strip_parens_and_refs(&ei.cond) {
        let some_binder = extract_some_or_ok_pat_ident(&el.pat)?;
        let opt_expr = lower_expr(&el.expr, env)?;
        let else_expr = lower_expr(else_syn, env)?;
        let binder_id = env.binder_depth;
        let saved_nonempty = env.nonempty_vars.clone();
        env.binder_depth += 1;
        env.push_scope();
        env.bind(some_binder, AlgoExpr::Bound(binder_id));
        let then_expr = lower_stmts(&ei.then_branch.stmts, env);
        env.pop_scope();
        env.binder_depth -= 1;
        env.nonempty_vars = saved_nonempty;
        let then_expr = then_expr?;

        return Some(build_map_or_expr(opt_expr, else_expr, binder_id, then_expr));
    }

    let cond = lower_expr(&ei.cond, env)?;
    let mut then_nonempty = BTreeSet::new();
    collect_nonempty_vars_from_cond(&ei.cond, true, &mut then_nonempty);
    let then_e =
        env.with_extra_nonempty(&then_nonempty, |e| lower_stmts(&ei.then_branch.stmts, e))?;
    let mut else_nonempty = BTreeSet::new();
    collect_nonempty_vars_from_cond(&ei.cond, false, &mut else_nonempty);
    let else_e = env.with_extra_nonempty(&else_nonempty, |e| lower_expr(else_syn, e))?;
    Some(AlgoExpr::If {
        cond: Box::new(cond),
        then_e: Box::new(then_e),
        else_e: Box::new(else_e),
    })
}

fn extract_newtype_pat_ident(pat: &syn::Pat) -> Option<String> {
    let mut cur = pat;
    loop {
        match cur {
            syn::Pat::Paren(pp) => cur = &pp.pat,
            syn::Pat::Reference(pr) if pr.mutability.is_none() => cur = &pr.pat,
            syn::Pat::Type(pt) => cur = &pt.pat,
            _ => break,
        }
    }
    let syn::Pat::TupleStruct(pts) = cur else {
        return None;
    };
    if pts.qself.is_some() || pts.path.segments.len() != 1 || pts.elems.len() != 1 {
        return None;
    }
    let name = pts.path.segments[0].ident.to_string();
    if matches!(name.as_str(), "Some" | "Ok" | "Err") {
        return None;
    }
    simple_pat_ident(&pts.elems[0])
}

fn extract_some_or_ok_pat_ident(pat: &syn::Pat) -> Option<String> {
    let syn::Pat::TupleStruct(pts) = pat else {
        return None;
    };
    let last = pts.path.segments.last()?;
    if !matches!(last.ident.to_string().as_str(), "Some" | "Ok") || pts.elems.len() != 1 {
        return None;
    }
    simple_pat_ident(&pts.elems[0])
}

fn is_none_err_or_wild_pat(pat: &syn::Pat) -> bool {
    match pat {
        syn::Pat::Wild(_) => true,
        syn::Pat::Ident(pi) if pi.subpat.is_none() && pi.ident == "None" => true,
        syn::Pat::Path(pp) => pp
            .path
            .segments
            .last()
            .is_some_and(|seg| seg.ident == "None"),
        syn::Pat::TupleStruct(pts) => {
            pts.path
                .segments
                .last()
                .is_some_and(|seg| seg.ident == "Err")
                && pts.elems.len() == 1
                && matches!(pts.elems[0], syn::Pat::Wild(_))
        }
        syn::Pat::Paren(pp) => is_none_err_or_wild_pat(&pp.pat),
        _ => false,
    }
}

fn pat_bool_lit(pat: &syn::Pat) -> Option<bool> {
    let mut cur = pat;
    while let syn::Pat::Paren(pp) = cur {
        cur = &pp.pat;
    }
    match cur {
        syn::Pat::Lit(syn::ExprLit {
            lit: syn::Lit::Bool(b),
            ..
        }) => Some(b.value),
        _ => None,
    }
}

fn is_wild_pat(pat: &syn::Pat) -> bool {
    let mut cur = pat;
    while let syn::Pat::Paren(pp) = cur {
        cur = &pp.pat;
    }
    matches!(cur, syn::Pat::Wild(_))
}

fn lower_match_expr(em: &syn::ExprMatch, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    if em.arms.len() < 2 || em.arms.iter().any(|a| a.guard.is_some()) {
        return None;
    }
    if em.arms.len() == 2 {
        if let Some(res) = try_lower_option_result_match(em, env) {
            return Some(res);
        }
        if let Some(res) = try_lower_bool_match(em, env) {
            return Some(res);
        }
    }
    try_lower_pat_match_chain(em, env)
}

fn try_lower_option_result_match(em: &syn::ExprMatch, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let (some_arm, none_arm) = if extract_some_or_ok_pat_ident(&em.arms[0].pat).is_some()
        && is_none_err_or_wild_pat(&em.arms[1].pat)
    {
        (&em.arms[0], &em.arms[1])
    } else if extract_some_or_ok_pat_ident(&em.arms[1].pat).is_some()
        && is_none_err_or_wild_pat(&em.arms[0].pat)
    {
        (&em.arms[1], &em.arms[0])
    } else {
        return None;
    };

    let some_binder = extract_some_or_ok_pat_ident(&some_arm.pat)?;
    let opt_expr = lower_expr(&em.expr, env)?;
    let none_expr = lower_expr(&none_arm.body, env)?;

    let binder_id = env.binder_depth;
    let saved_nonempty = env.nonempty_vars.clone();
    env.binder_depth += 1;
    env.push_scope();
    env.bind(some_binder, AlgoExpr::Bound(binder_id));
    let some_expr = lower_expr(&some_arm.body, env);
    env.pop_scope();
    env.binder_depth -= 1;
    env.nonempty_vars = saved_nonempty;
    let some_expr = some_expr?;

    Some(build_map_or_expr(opt_expr, none_expr, binder_id, some_expr))
}

fn try_lower_bool_match(em: &syn::ExprMatch, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let (then_arm, else_arm) = match (pat_bool_lit(&em.arms[0].pat), pat_bool_lit(&em.arms[1].pat))
    {
        (Some(true), Some(false)) => (&em.arms[0], &em.arms[1]),
        (Some(false), Some(true)) => (&em.arms[1], &em.arms[0]),
        (Some(true), None) if is_wild_pat(&em.arms[1].pat) => (&em.arms[0], &em.arms[1]),
        (Some(false), None) if is_wild_pat(&em.arms[1].pat) => (&em.arms[1], &em.arms[0]),
        _ => return None,
    };
    let cond = lower_expr(&em.expr, env)?;
    let mut then_nonempty = BTreeSet::new();
    collect_nonempty_vars_from_cond(&em.expr, true, &mut then_nonempty);
    let then_e = env.with_extra_nonempty(&then_nonempty, |e| lower_expr(&then_arm.body, e))?;
    let mut else_nonempty = BTreeSet::new();
    collect_nonempty_vars_from_cond(&em.expr, false, &mut else_nonempty);
    let else_e = env.with_extra_nonempty(&else_nonempty, |e| lower_expr(&else_arm.body, e))?;
    env.charge(1)?;
    Some(AlgoExpr::If {
        cond: Box::new(cond),
        then_e: Box::new(then_e),
        else_e: Box::new(else_e),
    })
}

fn try_lower_pat_match_chain(em: &syn::ExprMatch, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let last = em.arms.last()?;
    if !is_wild_pat(&last.pat) {
        return None;
    }
    let scrut = lower_expr(&em.expr, env)?;
    let mut acc = lower_expr(&last.body, env)?;
    for arm in em.arms[..em.arms.len() - 1].iter().rev() {
        let cond = lower_pat_predicate(&scrut, &arm.pat, env)?;
        let then_e = lower_expr(&arm.body, env)?;
        env.charge(1)?;
        acc = AlgoExpr::If {
            cond: Box::new(cond),
            then_e: Box::new(then_e),
            else_e: Box::new(acc),
        };
    }
    Some(acc)
}

/// Primitive receiver domain for bare ASCII predicate function paths (`u8::is_ascii_*`, `char::is_ascii_*`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum AsciiFnDomain {
    U8,
    Char,
}

/// Canonicalize a supported ASCII predicate method name into its static identifier.
pub(crate) fn canonical_ascii_predicate_name(name: &str) -> Option<&'static str> {
    match name {
        "is_ascii_hexdigit" => Some("is_ascii_hexdigit"),
        "is_ascii_digit" => Some("is_ascii_digit"),
        "is_ascii_lowercase" => Some("is_ascii_lowercase"),
        "is_ascii_uppercase" => Some("is_ascii_uppercase"),
        "is_ascii_alphanumeric" => Some("is_ascii_alphanumeric"),
        "is_ascii_alphabetic" => Some("is_ascii_alphabetic"),
        "is_ascii_control" => Some("is_ascii_control"),
        "is_ascii_whitespace" => Some("is_ascii_whitespace"),
        "is_ascii_graphic" => Some("is_ascii_graphic"),
        "is_ascii_punctuation" => Some("is_ascii_punctuation"),
        _ => None,
    }
}

/// Recognize bare ASCII predicate function paths (`u8::is_ascii_*` or `char::is_ascii_*`).
pub(crate) fn parse_ascii_fn_path(expr: &syn::Expr) -> Option<(AsciiFnDomain, &'static str)> {
    let syn::Expr::Path(ep) = strip_parens_expr(expr) else {
        return None;
    };
    if !ep.attrs.is_empty() || ep.qself.is_some() || ep.path.segments.len() != 2 {
        return None;
    }
    if !ep
        .path
        .segments
        .iter()
        .all(|seg| matches!(seg.arguments, syn::PathArguments::None))
    {
        return None;
    }
    let domain = match ep.path.segments[0].ident.to_string().as_str() {
        "u8" => AsciiFnDomain::U8,
        "char" => AsciiFnDomain::Char,
        _ => return None,
    };
    let method = canonical_ascii_predicate_name(&ep.path.segments[1].ident.to_string())?;
    Some((domain, method))
}

fn build_ascii_pred_algo_expr(method: &str, subj: AlgoExpr) -> Option<AlgoExpr> {
    match method {
        "is_ascii_hexdigit" => Some(AlgoExpr::IsAsciiHexDigit(Box::new(subj))),
        "is_ascii_digit" => Some(AlgoExpr::IsAsciiDigit(Box::new(subj))),
        "is_ascii_uppercase" => Some(AlgoExpr::IsAsciiUppercase(Box::new(subj))),
        "is_ascii_lowercase" => Some(AlgoExpr::IsAsciiLowercase(Box::new(subj))),
        "is_ascii_alphabetic" => Some(AlgoExpr::IsAsciiAlphabetic(Box::new(subj))),
        "is_ascii_alphanumeric" => Some(AlgoExpr::IsAsciiAlphanumeric(Box::new(subj))),
        "is_ascii_control" => Some(AlgoExpr::IsAsciiControl(Box::new(subj))),
        "is_ascii_whitespace" => Some(AlgoExpr::IsAsciiWhitespace(Box::new(subj))),
        "is_ascii_graphic" => Some(AlgoExpr::IsAsciiGraphic(Box::new(subj))),
        "is_ascii_punctuation" => Some(AlgoExpr::IsAsciiPunctuation(Box::new(subj))),
        _ => None,
    }
}

/// Convert a strictly ASCII-sound predicate over `Bound(binder)` from `char` domain to `u8`
/// byte domain. Every non-ASCII UTF-8 scalar encodes exclusively to bytes `>= 0x80`, and
/// every atomic ASCII predicate/literal/range evaluates identically on a non-ASCII `char`
/// and on each of its UTF-8 bytes; therefore any boolean combination (`&&`, `||`, `!`, `if`)
/// of strictly ASCII predicates is 100% semantically equivalent on `s.chars().all/any` and
/// `s.bytes().all/any`. Strictly fail-closed on non-ASCII char literals or arbitrary ops.
fn try_convert_ascii_char_pred_to_bytes(pred: &AlgoExpr, binder: usize) -> Option<AlgoExpr> {
    match pred {
        AlgoExpr::Lit(AlgoLit::Bool(b)) => Some(AlgoExpr::Lit(AlgoLit::Bool(*b))),
        AlgoExpr::Unary(AlgoUnaryOp::Not, inner) => Some(AlgoExpr::Unary(
            AlgoUnaryOp::Not,
            Box::new(try_convert_ascii_char_pred_to_bytes(inner, binder)?),
        )),
        AlgoExpr::Binary(op @ (AlgoBinOp::And | AlgoBinOp::Or), a, b) => Some(AlgoExpr::Binary(
            *op,
            Box::new(try_convert_ascii_char_pred_to_bytes(a, binder)?),
            Box::new(try_convert_ascii_char_pred_to_bytes(b, binder)?),
        )),
        AlgoExpr::If {
            cond,
            then_e,
            else_e,
        } => Some(AlgoExpr::If {
            cond: Box::new(try_convert_ascii_char_pred_to_bytes(cond, binder)?),
            then_e: Box::new(try_convert_ascii_char_pred_to_bytes(then_e, binder)?),
            else_e: Box::new(try_convert_ascii_char_pred_to_bytes(else_e, binder)?),
        }),
        AlgoExpr::IsAsciiLowerHex(s)
        | AlgoExpr::IsAsciiHexDigit(s)
        | AlgoExpr::IsAsciiDigit(s)
        | AlgoExpr::IsAsciiUppercase(s)
        | AlgoExpr::IsAsciiLowercase(s)
        | AlgoExpr::IsAsciiAlphabetic(s)
        | AlgoExpr::IsAsciiAlphanumeric(s)
        | AlgoExpr::IsAsciiControl(s)
        | AlgoExpr::IsAsciiWhitespace(s)
        | AlgoExpr::IsAsciiGraphic(s)
        | AlgoExpr::IsAsciiPunctuation(s)
            if s.as_ref() == &AlgoExpr::Bound(binder) =>
        {
            Some(pred.clone())
        }
        AlgoExpr::Binary(
            op @ (AlgoBinOp::Eq
            | AlgoBinOp::Ne
            | AlgoBinOp::Lt
            | AlgoBinOp::Le
            | AlgoBinOp::Gt
            | AlgoBinOp::Ge),
            a,
            b,
        ) => {
            if a.as_ref() == &AlgoExpr::Bound(binder)
                && let AlgoExpr::Lit(AlgoLit::Char(ch)) = b.as_ref()
                && ch.is_ascii()
            {
                return Some(AlgoExpr::Binary(
                    *op,
                    Box::new(AlgoExpr::Bound(binder)),
                    Box::new(AlgoExpr::Lit(AlgoLit::Byte(*ch as u8))),
                ));
            }
            if b.as_ref() == &AlgoExpr::Bound(binder)
                && let AlgoExpr::Lit(AlgoLit::Char(ch)) = a.as_ref()
                && ch.is_ascii()
            {
                return Some(AlgoExpr::Binary(
                    *op,
                    Box::new(AlgoExpr::Lit(AlgoLit::Byte(*ch as u8))),
                    Box::new(AlgoExpr::Bound(binder)),
                ));
            }
            None
        }
        AlgoExpr::ByteSetContains { needle, bytes }
            if needle.as_ref() == &AlgoExpr::Bound(binder) && bytes.iter().all(u8::is_ascii) =>
        {
            Some(pred.clone())
        }
        _ => None,
    }
}

fn build_iter_pred_expr(is_all: bool, iter: AlgoExpr, binder: usize, pred: AlgoExpr) -> AlgoExpr {
    let (final_iter, final_pred) = match iter {
        AlgoExpr::Chars(inner) => {
            if let Some(byte_pred) = try_convert_ascii_char_pred_to_bytes(&pred, binder) {
                (AlgoExpr::Bytes(inner), byte_pred)
            } else {
                (AlgoExpr::Chars(inner), pred)
            }
        }
        other => (other, pred),
    };
    if is_all {
        AlgoExpr::IterAll {
            iter: Box::new(final_iter),
            binder,
            pred: Box::new(final_pred),
        }
    } else {
        AlgoExpr::IterAny {
            iter: Box::new(final_iter),
            binder,
            pred: Box::new(final_pred),
        }
    }
}

fn lower_iter_pred_arg(
    iter: &AlgoExpr,
    arg: &syn::Expr,
    env: &mut LowerEnv<'_>,
) -> Option<(usize, AlgoExpr)> {
    if let Some((domain, ascii_method)) = parse_ascii_fn_path(arg) {
        let domain_ok = match (iter, domain) {
            (AlgoExpr::Chars(_), AsciiFnDomain::Char) => true,
            (AlgoExpr::Bytes(_), AsciiFnDomain::U8) => true,
            (AlgoExpr::Chars(_) | AlgoExpr::Bytes(_) | AlgoExpr::SplitByte { .. }, _) => false,
            _ => true,
        };
        if !domain_ok {
            return None;
        }
        let binder = env.binder_depth;
        env.charge(2)?;
        let pred = build_ascii_pred_algo_expr(ascii_method, AlgoExpr::Bound(binder))?;
        return Some((binder, pred));
    }
    lower_unary_closure(arg, env)
}

fn lower_unary_closure(expr: &syn::Expr, env: &mut LowerEnv<'_>) -> Option<(usize, AlgoExpr)> {
    let syn::Expr::Closure(cl) = strip_parens_and_refs(expr) else {
        return None;
    };
    if cl.asyncness.is_some() || cl.inputs.len() != 1 {
        return None;
    }
    let param_name = simple_pat_ident(&cl.inputs[0])?;
    let binder_id = env.binder_depth;
    let saved_nonempty = env.nonempty_vars.clone();
    env.binder_depth += 1;
    env.push_scope();
    env.bind(param_name, AlgoExpr::Bound(binder_id));
    let body = lower_expr(&cl.body, env);
    env.pop_scope();
    env.binder_depth -= 1;
    env.nonempty_vars = saved_nonempty;
    Some((binder_id, body?))
}

fn lower_binary_closure(
    expr: &syn::Expr,
    env: &mut LowerEnv<'_>,
) -> Option<(usize, usize, AlgoExpr)> {
    let syn::Expr::Closure(cl) = strip_parens_and_refs(expr) else {
        return None;
    };
    if cl.asyncness.is_some() || cl.inputs.len() != 2 {
        return None;
    }
    let p0 = simple_pat_ident(&cl.inputs[0])?;
    let p1 = simple_pat_ident(&cl.inputs[1])?;
    let b0 = env.binder_depth;
    let b1 = env.binder_depth + 1;
    let saved_nonempty = env.nonempty_vars.clone();
    env.binder_depth += 2;
    env.push_scope();
    env.bind(p0, AlgoExpr::Bound(b0));
    env.bind(p1, AlgoExpr::Bound(b1));
    let body = lower_expr(&cl.body, env);
    env.pop_scope();
    env.binder_depth -= 2;
    env.nonempty_vars = saved_nonempty;
    Some((b0, b1, body?))
}

fn lower_method_call(mc: &syn::ExprMethodCall, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    if mc.turbofish.is_some() {
        return None;
    }
    let method = mc.method.to_string();

    // Range membership: `(lo..=hi).contains(&x)` / `(lo..hi).contains(&x)`
    if method == "contains"
        && mc.args.len() == 1
        && let syn::Expr::Range(er) = strip_parens_and_refs(&mc.receiver)
    {
        let needle = lower_expr(&mc.args[0], env)?;
        if matches!(er.limits, syn::RangeLimits::Closed(_))
            && let (Some(start), Some(end)) = (er.start.as_deref(), er.end.as_deref())
            && let (Some(lo), Some(hi)) = (lower_expr(start, env), lower_expr(end, env))
            && let Some(ascii_pred) = try_fold_ascii_closed_range(&needle, &lo, &hi)
        {
            return Some(ascii_pred);
        }
        let mut checks = Vec::new();
        if let Some(start) = er.start.as_deref() {
            let lo = lower_expr(start, env)?;
            checks.push(AlgoExpr::Binary(
                AlgoBinOp::Ge,
                Box::new(needle.clone()),
                Box::new(lo),
            ));
        }
        if let Some(end) = er.end.as_deref() {
            let hi = lower_expr(end, env)?;
            let hi_op = match er.limits {
                syn::RangeLimits::Closed(_) => AlgoBinOp::Le,
                syn::RangeLimits::HalfOpen(_) => AlgoBinOp::Lt,
            };
            checks.push(AlgoExpr::Binary(hi_op, Box::new(needle), Box::new(hi)));
        }
        return match checks.len() {
            0 => Some(AlgoExpr::Lit(AlgoLit::Bool(true))),
            1 => checks.into_iter().next(),
            _ => {
                let mut iter = checks.into_iter();
                let a = iter.next()?;
                let b = iter.next()?;
                Some(AlgoExpr::Binary(AlgoBinOp::And, Box::new(a), Box::new(b)))
            }
        };
    }

    // Byte-string literal membership: `b"_/.-[]$".contains(&c)`
    if method == "contains"
        && mc.args.len() == 1
        && let syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::ByteStr(lbs),
            ..
        }) = strip_parens_and_refs(&mc.receiver)
    {
        let needle = lower_expr(&mc.args[0], env)?;
        let bytes: Vec<u8> = lbs
            .value()
            .into_iter()
            .collect::<BTreeSet<u8>>()
            .into_iter()
            .collect();
        if bytes.is_empty() {
            return Some(AlgoExpr::Lit(AlgoLit::Bool(false)));
        }
        return Some(AlgoExpr::ByteSetContains {
            needle: Box::new(needle),
            bytes,
        });
    }

    match (method.as_str(), mc.args.len()) {
        ("bytes" | "as_bytes", 0) => {
            Some(AlgoExpr::Bytes(Box::new(lower_expr(&mc.receiver, env)?)))
        }
        ("chars", 0) => Some(AlgoExpr::Chars(Box::new(lower_expr(&mc.receiver, env)?))),
        ("len", 0) => Some(AlgoExpr::Len(Box::new(lower_expr(&mc.receiver, env)?))),
        ("is_empty", 0) => Some(AlgoExpr::Binary(
            AlgoBinOp::Eq,
            Box::new(AlgoExpr::Len(Box::new(lower_expr(&mc.receiver, env)?))),
            Box::new(AlgoExpr::Lit(AlgoLit::Int(0))),
        )),
        ("first", 0) => Some(AlgoExpr::SliceFirst(Box::new(lower_expr(
            &mc.receiver,
            env,
        )?))),
        ("get", 1) => {
            let recv = lower_expr(&mc.receiver, env)?;
            if expr_nonneg_int_lit(&mc.args[0]) == Some(0) {
                return Some(AlgoExpr::SliceFirst(Box::new(recv)));
            }
            if let syn::Expr::Range(er) = strip_parens_and_refs(&mc.args[0])
                && matches!(er.limits, syn::RangeLimits::HalfOpen(_))
                && er.end.is_none()
                && er.start.as_deref().and_then(expr_nonneg_int_lit) == Some(1)
            {
                return Some(AlgoExpr::SliceGetTail(Box::new(recv)));
            }
            None
        }
        ("copied" | "cloned", 0) => lower_expr(&mc.receiver, env),
        ("contains", 1) => Some(AlgoExpr::Contains(
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        (
            "is_ascii_hexdigit"
            | "is_ascii_digit"
            | "is_ascii_uppercase"
            | "is_ascii_lowercase"
            | "is_ascii_alphabetic"
            | "is_ascii_alphanumeric"
            | "is_ascii_control"
            | "is_ascii_whitespace"
            | "is_ascii_graphic"
            | "is_ascii_punctuation",
            0,
        ) => {
            let subj = lower_expr(&mc.receiver, env)?;
            build_ascii_pred_algo_expr(&method, subj)
        }
        ("strip_prefix", 1) => Some(AlgoExpr::StripPrefix(
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        ("wrapping_add", 1) => Some(AlgoExpr::Binary(
            AlgoBinOp::WrappingAdd,
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        ("wrapping_sub", 1) => Some(AlgoExpr::Binary(
            AlgoBinOp::WrappingSub,
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        ("wrapping_mul", 1) => Some(AlgoExpr::Binary(
            AlgoBinOp::WrappingMul,
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        ("checked_add", 1) => Some(AlgoExpr::Binary(
            AlgoBinOp::CheckedAdd,
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        ("checked_sub", 1) => Some(AlgoExpr::Binary(
            AlgoBinOp::CheckedSub,
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        ("saturating_add", 1) => Some(AlgoExpr::Binary(
            AlgoBinOp::SaturatingAdd,
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        ("saturating_sub", 1) => Some(AlgoExpr::Binary(
            AlgoBinOp::SaturatingSub,
            Box::new(lower_expr(&mc.receiver, env)?),
            Box::new(lower_expr(&mc.args[0], env)?),
        )),
        ("ok", 0) => Some(AlgoExpr::ResultOk(Box::new(lower_expr(&mc.receiver, env)?))),
        ("map_or", 2) => {
            let scrut = lower_expr(&mc.receiver, env)?;
            let default = lower_expr(&mc.args[0], env)?;
            let (binder, body) = lower_unary_closure(&mc.args[1], env)?;
            Some(build_map_or_expr(scrut, default, binder, body))
        }
        ("all", 1) => {
            let iter = lower_iter_expr(&mc.receiver, env)?;
            let (binder, pred) = lower_iter_pred_arg(&iter, &mc.args[0], env)?;
            Some(build_iter_pred_expr(true, iter, binder, pred))
        }
        ("any", 1) => {
            let iter = lower_iter_expr(&mc.receiver, env)?;
            let (binder, pred) = lower_iter_pred_arg(&iter, &mc.args[0], env)?;
            Some(build_iter_pred_expr(false, iter, binder, pred))
        }
        ("fold", 2) => {
            let iter = lower_iter_expr(&mc.receiver, env)?;
            let init = lower_expr(&mc.args[0], env)?;
            let (acc, item, body) = lower_binary_closure(&mc.args[1], env)?;
            Some(AlgoExpr::IterFold {
                iter: Box::new(iter),
                init: Box::new(init),
                acc,
                item,
                body: Box::new(body),
            })
        }
        ("is_some_and" | "is_ok_and", 1) => {
            let opt = lower_expr(&mc.receiver, env)?;
            let (binder, pred) = lower_unary_closure(&mc.args[0], env)?;
            Some(AlgoExpr::OptionIsSomeAnd {
                opt: Box::new(opt),
                binder,
                pred: Box::new(pred),
            })
        }
        ("is_none_or", 1) => {
            let scrut = lower_expr(&mc.receiver, env)?;
            let (binder, body) = lower_unary_closure(&mc.args[0], env)?;
            Some(AlgoExpr::MapOr {
                scrut: Box::new(scrut),
                default: Box::new(AlgoExpr::Lit(AlgoLit::Bool(true))),
                binder,
                body: Box::new(body),
            })
        }
        ("unwrap_or", 1) => Some(AlgoExpr::OptionUnwrapOr {
            opt: Box::new(lower_expr(&mc.receiver, env)?),
            default: Box::new(lower_expr(&mc.args[0], env)?),
        }),
        _ => {
            // Inline same-type inherent helper calls on `self`: `self.helper(args...)`.
            if env.inline_depth > 0
                && is_ident_expr(&mc.receiver, DESUGARED_SELF_PARAM)
                && let Some(tname) = env.self_type
            {
                let qualified = format!("{tname}::{method}");
                if let Some((param_count, helper_body)) = env.helpers.get(&qualified)
                    && *param_count == mc.args.len() + 1
                {
                    let mut lowered_args = Vec::with_capacity(mc.args.len() + 1);
                    lowered_args.push(lower_expr(&mc.receiver, env)?);
                    for arg in &mc.args {
                        lowered_args.push(lower_expr(arg, env)?);
                    }
                    env.inline_depth -= 1;
                    let inlined = helper_body.substitute_params(&lowered_args, env.binder_depth);
                    env.inline_depth += 1;
                    if let Some(expr) = inlined {
                        env.charge(expr.node_count())?;
                        return Some(expr);
                    }
                }
            }
            None
        }
    }
}

fn is_primitive_int_name(name: &str) -> bool {
    matches!(
        name,
        "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize"
    )
}

fn lower_call_expr(ec: &syn::ExprCall, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let syn::Expr::Path(ep) = strip_parens_and_refs(&ec.func) else {
        return None;
    };
    if ep.qself.is_some() {
        return None;
    }
    let segs: Vec<String> = ep
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();

    // Canonical synthetic call produced by `normalize::canonicalize_fn_block`:
    // `::__vein_sem::is_ascii_lower_hex(<subject>)`
    if segs.len() == 2
        && segs[0] == "__vein_sem"
        && segs[1] == "is_ascii_lower_hex"
        && ec.args.len() == 1
    {
        let arg = lower_expr(&ec.args[0], env)?;
        return Some(AlgoExpr::IsAsciiLowerHex(Box::new(arg)));
    }

    // UFCS ASCII predicates: `u8::is_ascii_*(&b)` / `char::is_ascii_*(&c)`
    if ec.args.len() == 1
        && let Some((_, ascii_method)) = parse_ascii_fn_path(&ec.func)
    {
        let arg = lower_expr(&ec.args[0], env)?;
        return build_ascii_pred_algo_expr(ascii_method, arg);
    }

    // Checked integer conversion: `u8::try_from(x)`..`usize::try_from(x)`, `i8::try_from(x)`..`isize::try_from(x)`
    if segs.len() == 2
        && segs[1] == "try_from"
        && is_primitive_int_name(&segs[0])
        && ec.args.len() == 1
    {
        let value = lower_expr(&ec.args[0], env)?;
        return Some(AlgoExpr::IntTryFrom {
            target: segs[0].clone(),
            value: Box::new(value),
        });
    }

    let callee = segs.join("::");
    let mut lowered_args = Vec::with_capacity(ec.args.len());
    for arg in &ec.args {
        lowered_args.push(lower_expr(arg, env)?);
    }

    // Inline pure same-file helper functions (bounded by `MAX_HELPER_INLINE_DEPTH`).
    if env.inline_depth > 0
        && let Some((param_count, helper_body)) = env.helpers.get(&callee)
        && *param_count == lowered_args.len()
    {
        env.inline_depth -= 1;
        let inlined = helper_body.substitute_params(&lowered_args, env.binder_depth);
        env.inline_depth += 1;
        if let Some(expr) = inlined {
            env.charge(expr.node_count())?;
            return Some(expr);
        }
    }

    Some(AlgoExpr::Call {
        callee,
        args: lowered_args,
    })
}

fn lower_macro_expr(em: &syn::ExprMacro, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let Ok(ParsedMacroBody::Matches {
        expr: scrutinee,
        pat,
        guard: None,
    }) = parse_known_macro(&em.mac)?
    else {
        return None;
    };
    let subj = lower_expr(&scrutinee, env)?;
    lower_pat_predicate(&subj, &pat, env)
}

fn lower_pat_predicate(
    subj: &AlgoExpr,
    pat: &syn::Pat,
    env: &mut LowerEnv<'_>,
) -> Option<AlgoExpr> {
    match pat {
        syn::Pat::Or(po) => {
            if let Some(bytes) = extract_or_byte_literals(&po.cases) {
                env.charge(1)?;
                return Some(AlgoExpr::ByteSetContains {
                    needle: Box::new(subj.clone()),
                    bytes,
                });
            }
            let mut iter = po.cases.iter();
            let first = lower_pat_predicate(subj, iter.next()?, env)?;
            let mut acc = first;
            for case in iter {
                let rhs = lower_pat_predicate(subj, case, env)?;
                env.charge(1)?;
                acc = AlgoExpr::Binary(AlgoBinOp::Or, Box::new(acc), Box::new(rhs));
            }
            Some(acc)
        }
        syn::Pat::Range(pr) => {
            let start = pr.start.as_deref()?;
            let end = pr.end.as_deref()?;
            let lo = lower_expr(start, env)?;
            let hi = lower_expr(end, env)?;
            if matches!(pr.limits, syn::RangeLimits::Closed(_))
                && let Some(ascii_pred) = try_fold_ascii_closed_range(subj, &lo, &hi)
            {
                env.charge(1)?;
                return Some(ascii_pred);
            }
            let hi_op = match pr.limits {
                syn::RangeLimits::Closed(_) => AlgoBinOp::Le,
                syn::RangeLimits::HalfOpen(_) => AlgoBinOp::Lt,
            };
            env.charge(3)?;
            Some(AlgoExpr::Binary(
                AlgoBinOp::And,
                Box::new(AlgoExpr::Binary(
                    AlgoBinOp::Ge,
                    Box::new(subj.clone()),
                    Box::new(lo),
                )),
                Box::new(AlgoExpr::Binary(
                    hi_op,
                    Box::new(subj.clone()),
                    Box::new(hi),
                )),
            ))
        }
        syn::Pat::Lit(pl) => {
            let lit = lower_lit(&pl.lit)?;
            env.charge(1)?;
            Some(AlgoExpr::Binary(
                AlgoBinOp::Eq,
                Box::new(subj.clone()),
                Box::new(lit),
            ))
        }
        syn::Pat::Path(pp) if pp.qself.is_none() => {
            let rendered = pp
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            env.charge(1)?;
            Some(AlgoExpr::Binary(
                AlgoBinOp::Eq,
                Box::new(subj.clone()),
                Box::new(AlgoExpr::Free(rendered)),
            ))
        }
        syn::Pat::Paren(pp) => lower_pat_predicate(subj, &pp.pat, env),
        _ => None,
    }
}

fn extract_or_byte_literals(
    cases: &syn::punctuated::Punctuated<syn::Pat, syn::Token![|]>,
) -> Option<Vec<u8>> {
    if cases.is_empty() {
        return None;
    }
    let mut set = BTreeSet::new();
    for pat in cases {
        let mut cur = pat;
        while let syn::Pat::Paren(pp) = cur {
            cur = &pp.pat;
        }
        let syn::Pat::Lit(pl) = cur else {
            return None;
        };
        let syn::Lit::Byte(lb) = &pl.lit else {
            return None;
        };
        set.insert(lb.value());
    }
    Some(set.into_iter().collect())
}

fn try_fold_ascii_closed_range(subj: &AlgoExpr, lo: &AlgoExpr, hi: &AlgoExpr) -> Option<AlgoExpr> {
    match (lo, hi) {
        (AlgoExpr::Lit(AlgoLit::Byte(b'0')), AlgoExpr::Lit(AlgoLit::Byte(b'9')))
        | (AlgoExpr::Lit(AlgoLit::Char('0')), AlgoExpr::Lit(AlgoLit::Char('9'))) => {
            Some(AlgoExpr::IsAsciiDigit(Box::new(subj.clone())))
        }
        (AlgoExpr::Lit(AlgoLit::Byte(b'a')), AlgoExpr::Lit(AlgoLit::Byte(b'z')))
        | (AlgoExpr::Lit(AlgoLit::Char('a')), AlgoExpr::Lit(AlgoLit::Char('z'))) => {
            Some(AlgoExpr::IsAsciiLowercase(Box::new(subj.clone())))
        }
        (AlgoExpr::Lit(AlgoLit::Byte(b'A')), AlgoExpr::Lit(AlgoLit::Byte(b'Z')))
        | (AlgoExpr::Lit(AlgoLit::Char('A')), AlgoExpr::Lit(AlgoLit::Char('Z'))) => {
            Some(AlgoExpr::IsAsciiUppercase(Box::new(subj.clone())))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Bounded Union-Find E-Graph (`AlgoEGraph`)
// ---------------------------------------------------------------------------

type EClassId = usize;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ENode {
    Param(usize),
    Bound(usize),
    Free(String),
    Lit(AlgoLit),
    Unary(AlgoUnaryOp, EClassId),
    Binary(AlgoBinOp, EClassId, EClassId),
    IterAll(EClassId, usize, EClassId),
    IterAny(EClassId, usize, EClassId),
    IterFold(EClassId, EClassId, usize, usize, EClassId),
    Bytes(EClassId),
    Chars(EClassId),
    SplitByte(EClassId, u8),
    Len(EClassId),
    SliceFirst(EClassId),
    SliceTail(EClassId),
    SliceGetTail(EClassId),
    SliceIndexZero(EClassId),
    IsAsciiLowerHex(EClassId),
    IsAsciiHexDigit(EClassId),
    IsAsciiDigit(EClassId),
    IsAsciiUppercase(EClassId),
    IsAsciiLowercase(EClassId),
    IsAsciiAlphabetic(EClassId),
    IsAsciiAlphanumeric(EClassId),
    IsAsciiControl(EClassId),
    IsAsciiWhitespace(EClassId),
    IsAsciiGraphic(EClassId),
    IsAsciiPunctuation(EClassId),
    ByteSetContains(EClassId, Vec<u8>),
    Contains(EClassId, EClassId),
    IntTryFrom(String, EClassId),
    ResultOk(EClassId),
    MapOr(EClassId, EClassId, usize, EClassId),
    OptionIsSomeAnd(EClassId, usize, EClassId),
    OptionUnwrapOr(EClassId, EClassId),
    StripPrefix(EClassId, EClassId),
    Field(EClassId, String),
    Struct(String, Vec<(String, EClassId)>),
    If(EClassId, EClassId, EClassId),
    Call(String, Vec<EClassId>),
}

/// Bounded union-find e-graph for deterministic algebraic equality saturation.
#[derive(Debug, Default)]
pub struct AlgoEGraph {
    parent: Vec<EClassId>,
    classes: BTreeMap<EClassId, BTreeSet<ENode>>,
    hashcons: BTreeMap<ENode, EClassId>,
    node_count: usize,
}

enum RewriteAction {
    UnionClasses(EClassId, EClassId),
    AddAndUnion(EClassId, ENode),
    AddNestedAndUnion {
        target: EClassId,
        op: AlgoBinOp,
        left_inner: ENode,
        right_inner: ENode,
    },
    AddUnaryOfBinaryAndUnion {
        target: EClassId,
        unary: AlgoUnaryOp,
        inner: ENode,
    },
    AddBinaryWithRightLitAndUnion {
        target: EClassId,
        op: AlgoBinOp,
        lhs: EClassId,
        rhs_lit: AlgoLit,
    },
    AddNegatedMapOrAndUnion {
        target: EClassId,
        scrut: EClassId,
        default: EClassId,
        binder: usize,
        body: EClassId,
    },
    AddNegatedIsSomeAndUnion {
        target: EClassId,
        scrut: EClassId,
        binder: usize,
        pred: EClassId,
    },
    AddIterDualAndUnion {
        target: EClassId,
        to_all: bool,
        iter: EClassId,
        binder: usize,
        pred: EClassId,
    },
    AddLeftAssocAndUnion {
        target: EClassId,
        op: AlgoBinOp,
        a: EClassId,
        b: EClassId,
        c: EClassId,
    },
    AddIfFlipBinaryAndUnion {
        target: EClassId,
        cond_node: ENode,
        then_e: EClassId,
        else_e: EClassId,
    },
    AddIfFlipDeMorganAndUnion {
        target: EClassId,
        dual_op: AlgoBinOp,
        a: EClassId,
        b: EClassId,
        then_e: EClassId,
        else_e: EClassId,
    },
}

impl AlgoEGraph {
    /// Create an empty bounded e-graph.
    pub fn new() -> Self {
        Self::default()
    }

    fn find(&mut self, id: EClassId) -> EClassId {
        let mut root = id;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        let mut cur = id;
        while self.parent[cur] != root {
            let next = self.parent[cur];
            self.parent[cur] = root;
            cur = next;
        }
        root
    }

    fn find_const(&self, mut id: EClassId) -> EClassId {
        while self.parent[id] != id {
            id = self.parent[id];
        }
        id
    }

    fn canonicalize_node(&mut self, node: ENode) -> ENode {
        match node {
            ENode::Param(i) => ENode::Param(i),
            ENode::Bound(i) => ENode::Bound(i),
            ENode::Free(s) => ENode::Free(s),
            ENode::Lit(l) => ENode::Lit(l),
            ENode::Unary(op, a) => ENode::Unary(op, self.find(a)),
            ENode::Binary(op, a, b) => ENode::Binary(op, self.find(a), self.find(b)),
            ENode::IterAll(it, b, p) => ENode::IterAll(self.find(it), b, self.find(p)),
            ENode::IterAny(it, b, p) => ENode::IterAny(self.find(it), b, self.find(p)),
            ENode::IterFold(it, init, a, i, body) => {
                ENode::IterFold(self.find(it), self.find(init), a, i, self.find(body))
            }
            ENode::Bytes(a) => ENode::Bytes(self.find(a)),
            ENode::Chars(a) => ENode::Chars(self.find(a)),
            ENode::SplitByte(a, sep) => ENode::SplitByte(self.find(a), sep),
            ENode::Len(a) => ENode::Len(self.find(a)),
            ENode::SliceFirst(a) => ENode::SliceFirst(self.find(a)),
            ENode::SliceTail(a) => ENode::SliceTail(self.find(a)),
            ENode::SliceGetTail(a) => ENode::SliceGetTail(self.find(a)),
            ENode::SliceIndexZero(a) => ENode::SliceIndexZero(self.find(a)),
            ENode::IsAsciiLowerHex(a) => ENode::IsAsciiLowerHex(self.find(a)),
            ENode::IsAsciiHexDigit(a) => ENode::IsAsciiHexDigit(self.find(a)),
            ENode::IsAsciiDigit(a) => ENode::IsAsciiDigit(self.find(a)),
            ENode::IsAsciiUppercase(a) => ENode::IsAsciiUppercase(self.find(a)),
            ENode::IsAsciiLowercase(a) => ENode::IsAsciiLowercase(self.find(a)),
            ENode::IsAsciiAlphabetic(a) => ENode::IsAsciiAlphabetic(self.find(a)),
            ENode::IsAsciiAlphanumeric(a) => ENode::IsAsciiAlphanumeric(self.find(a)),
            ENode::IsAsciiControl(a) => ENode::IsAsciiControl(self.find(a)),
            ENode::IsAsciiWhitespace(a) => ENode::IsAsciiWhitespace(self.find(a)),
            ENode::IsAsciiGraphic(a) => ENode::IsAsciiGraphic(self.find(a)),
            ENode::IsAsciiPunctuation(a) => ENode::IsAsciiPunctuation(self.find(a)),
            ENode::ByteSetContains(a, bytes) => ENode::ByteSetContains(self.find(a), bytes),
            ENode::Contains(a, b) => ENode::Contains(self.find(a), self.find(b)),
            ENode::IntTryFrom(t, a) => ENode::IntTryFrom(t, self.find(a)),
            ENode::ResultOk(a) => ENode::ResultOk(self.find(a)),
            ENode::MapOr(s, d, b, body) => {
                ENode::MapOr(self.find(s), self.find(d), b, self.find(body))
            }
            ENode::OptionIsSomeAnd(o, b, p) => {
                ENode::OptionIsSomeAnd(self.find(o), b, self.find(p))
            }
            ENode::OptionUnwrapOr(o, d) => ENode::OptionUnwrapOr(self.find(o), self.find(d)),
            ENode::StripPrefix(a, b) => ENode::StripPrefix(self.find(a), self.find(b)),
            ENode::Field(a, name) => ENode::Field(self.find(a), name),
            ENode::Struct(name, fields) => {
                let canon_fields = fields
                    .into_iter()
                    .map(|(fname, fid)| (fname, self.find(fid)))
                    .collect();
                ENode::Struct(name, canon_fields)
            }
            ENode::If(c, t, e) => ENode::If(self.find(c), self.find(t), self.find(e)),
            ENode::Call(name, args) => {
                let canon_args = args.into_iter().map(|a| self.find(a)).collect();
                ENode::Call(name, canon_args)
            }
        }
    }

    fn add_node(&mut self, node: ENode) -> Option<EClassId> {
        let canon = self.canonicalize_node(node);
        if let Some(&existing) = self.hashcons.get(&canon) {
            return Some(self.find(existing));
        }
        if self.node_count >= MAX_ENODES {
            return None;
        }
        let id = self.parent.len();
        self.parent.push(id);
        let mut set = BTreeSet::new();
        set.insert(canon.clone());
        self.classes.insert(id, set);
        self.hashcons.insert(canon, id);
        self.node_count += 1;
        Some(id)
    }

    fn union(&mut self, a: EClassId, b: EClassId) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        let (keep, drop) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.parent[drop] = keep;
        if let Some(dropped_nodes) = self.classes.remove(&drop)
            && let Some(kept_nodes) = self.classes.get_mut(&keep)
        {
            kept_nodes.extend(dropped_nodes);
        }
        true
    }

    fn rebuild(&mut self) {
        let max_passes = self.classes.len().saturating_add(1);
        for _ in 0..max_passes {
            let mut new_hashcons: BTreeMap<ENode, EClassId> = BTreeMap::new();
            let mut pending_unions: Vec<(EClassId, EClassId)> = Vec::new();
            let class_ids: Vec<EClassId> = self.classes.keys().copied().collect();

            for cid in class_ids {
                let Some(nodes) = self.classes.remove(&cid) else {
                    continue;
                };
                let root = self.find(cid);
                let mut recanon = BTreeSet::new();
                for node in nodes {
                    let cn = self.canonicalize_node(node);
                    if let Some(&prev_class) = new_hashcons.get(&cn) {
                        let pr = self.find(prev_class);
                        if pr != root {
                            pending_unions.push((pr, root));
                        }
                    } else {
                        new_hashcons.insert(cn.clone(), root);
                    }
                    recanon.insert(cn);
                }
                self.classes.entry(root).or_default().extend(recanon);
            }
            self.hashcons = new_hashcons;

            let mut merged_any = false;
            for (a, b) in pending_unions {
                if self.union(a, b) {
                    merged_any = true;
                }
            }
            if !merged_any {
                break;
            }
        }
    }

    /// Insert an [`AlgoExpr`] into the e-graph, returning its root e-class ID.
    pub fn add_expr(&mut self, expr: &AlgoExpr) -> Option<EClassId> {
        let node = match expr {
            AlgoExpr::Param(i) => ENode::Param(*i),
            AlgoExpr::Bound(i) => ENode::Bound(*i),
            AlgoExpr::Free(s) => ENode::Free(s.clone()),
            AlgoExpr::Lit(l) => ENode::Lit(l.clone()),
            AlgoExpr::Unary(op, a) => ENode::Unary(*op, self.add_expr(a)?),
            AlgoExpr::Binary(op, a, b) => ENode::Binary(*op, self.add_expr(a)?, self.add_expr(b)?),
            AlgoExpr::IterAll { iter, binder, pred } => {
                ENode::IterAll(self.add_expr(iter)?, *binder, self.add_expr(pred)?)
            }
            AlgoExpr::IterAny { iter, binder, pred } => {
                ENode::IterAny(self.add_expr(iter)?, *binder, self.add_expr(pred)?)
            }
            AlgoExpr::IterFold {
                iter,
                init,
                acc,
                item,
                body,
            } => ENode::IterFold(
                self.add_expr(iter)?,
                self.add_expr(init)?,
                *acc,
                *item,
                self.add_expr(body)?,
            ),
            AlgoExpr::Bytes(a) => ENode::Bytes(self.add_expr(a)?),
            AlgoExpr::Chars(a) => ENode::Chars(self.add_expr(a)?),
            AlgoExpr::SplitByte { input, sep } => ENode::SplitByte(self.add_expr(input)?, *sep),
            AlgoExpr::Len(a) => ENode::Len(self.add_expr(a)?),
            AlgoExpr::SliceFirst(a) => ENode::SliceFirst(self.add_expr(a)?),
            AlgoExpr::SliceTail(a) => ENode::SliceTail(self.add_expr(a)?),
            AlgoExpr::SliceGetTail(a) => ENode::SliceGetTail(self.add_expr(a)?),
            AlgoExpr::SliceIndexZero(a) => ENode::SliceIndexZero(self.add_expr(a)?),
            AlgoExpr::IsAsciiLowerHex(a) => ENode::IsAsciiLowerHex(self.add_expr(a)?),
            AlgoExpr::IsAsciiHexDigit(a) => ENode::IsAsciiHexDigit(self.add_expr(a)?),
            AlgoExpr::IsAsciiDigit(a) => ENode::IsAsciiDigit(self.add_expr(a)?),
            AlgoExpr::IsAsciiUppercase(a) => ENode::IsAsciiUppercase(self.add_expr(a)?),
            AlgoExpr::IsAsciiLowercase(a) => ENode::IsAsciiLowercase(self.add_expr(a)?),
            AlgoExpr::IsAsciiAlphabetic(a) => ENode::IsAsciiAlphabetic(self.add_expr(a)?),
            AlgoExpr::IsAsciiAlphanumeric(a) => ENode::IsAsciiAlphanumeric(self.add_expr(a)?),
            AlgoExpr::IsAsciiControl(a) => ENode::IsAsciiControl(self.add_expr(a)?),
            AlgoExpr::IsAsciiWhitespace(a) => ENode::IsAsciiWhitespace(self.add_expr(a)?),
            AlgoExpr::IsAsciiGraphic(a) => ENode::IsAsciiGraphic(self.add_expr(a)?),
            AlgoExpr::IsAsciiPunctuation(a) => ENode::IsAsciiPunctuation(self.add_expr(a)?),
            AlgoExpr::ByteSetContains { needle, bytes } => {
                ENode::ByteSetContains(self.add_expr(needle)?, bytes.clone())
            }
            AlgoExpr::Contains(a, b) => ENode::Contains(self.add_expr(a)?, self.add_expr(b)?),
            AlgoExpr::IntTryFrom { target, value } => {
                ENode::IntTryFrom(target.clone(), self.add_expr(value)?)
            }
            AlgoExpr::ResultOk(a) => ENode::ResultOk(self.add_expr(a)?),
            AlgoExpr::MapOr {
                scrut,
                default,
                binder,
                body,
            } => ENode::MapOr(
                self.add_expr(scrut)?,
                self.add_expr(default)?,
                *binder,
                self.add_expr(body)?,
            ),
            AlgoExpr::OptionIsSomeAnd { opt, binder, pred } => {
                ENode::OptionIsSomeAnd(self.add_expr(opt)?, *binder, self.add_expr(pred)?)
            }
            AlgoExpr::OptionUnwrapOr { opt, default } => {
                ENode::OptionUnwrapOr(self.add_expr(opt)?, self.add_expr(default)?)
            }
            AlgoExpr::StripPrefix(a, b) => ENode::StripPrefix(self.add_expr(a)?, self.add_expr(b)?),
            AlgoExpr::Field(a, name) => ENode::Field(self.add_expr(a)?, name.clone()),
            AlgoExpr::Struct { name, fields } => {
                let mut field_ids = Vec::with_capacity(fields.len());
                for (fname, fexpr) in fields {
                    field_ids.push((fname.clone(), self.add_expr(fexpr)?));
                }
                ENode::Struct(name.clone(), field_ids)
            }
            AlgoExpr::If {
                cond,
                then_e,
                else_e,
            } => ENode::If(
                self.add_expr(cond)?,
                self.add_expr(then_e)?,
                self.add_expr(else_e)?,
            ),
            AlgoExpr::Call { callee, args } => {
                let mut ids = Vec::with_capacity(args.len());
                for arg in args {
                    ids.push(self.add_expr(arg)?);
                }
                ENode::Call(callee.clone(), ids)
            }
        };
        self.add_node(node)
    }

    /// Run bounded equality saturation up to [`MAX_SATURATION_ITERS`] iterations or
    /// [`MAX_ENODES`] total e-nodes.
    pub fn saturate(&mut self) {
        for _ in 0..MAX_SATURATION_ITERS {
            let before_nodes = self.node_count;
            let actions = self.collect_rewrites();
            let mut changed = false;

            for action in actions {
                match action {
                    RewriteAction::UnionClasses(a, b) => {
                        if self.union(a, b) {
                            changed = true;
                        }
                    }
                    RewriteAction::AddAndUnion(target, node) => {
                        if let Some(id) = self.add_node(node)
                            && self.union(target, id)
                        {
                            changed = true;
                        }
                    }
                    RewriteAction::AddNestedAndUnion {
                        target,
                        op,
                        left_inner,
                        right_inner,
                    } => {
                        if let (Some(l), Some(r)) =
                            (self.add_node(left_inner), self.add_node(right_inner))
                            && let Some(outer) = self.add_node(ENode::Binary(op, l, r))
                            && self.union(target, outer)
                        {
                            changed = true;
                        }
                    }
                    RewriteAction::AddUnaryOfBinaryAndUnion {
                        target,
                        unary,
                        inner,
                    } => {
                        if let Some(inner_id) = self.add_node(inner)
                            && let Some(outer) = self.add_node(ENode::Unary(unary, inner_id))
                            && self.union(target, outer)
                        {
                            changed = true;
                        }
                    }
                    RewriteAction::AddBinaryWithRightLitAndUnion {
                        target,
                        op,
                        lhs,
                        rhs_lit,
                    } => {
                        if let Some(rhs) = self.add_node(ENode::Lit(rhs_lit))
                            && let Some(outer) = self.add_node(ENode::Binary(op, lhs, rhs))
                            && self.union(target, outer)
                        {
                            changed = true;
                        }
                    }
                    RewriteAction::AddNegatedMapOrAndUnion {
                        target,
                        scrut,
                        default,
                        binder,
                        body,
                    } => {
                        if let (Some(nd), Some(nb)) = (
                            self.add_node(ENode::Unary(AlgoUnaryOp::Not, default)),
                            self.add_node(ENode::Unary(AlgoUnaryOp::Not, body)),
                        ) && let Some(outer) = self.add_node(ENode::MapOr(scrut, nd, binder, nb))
                            && self.union(target, outer)
                        {
                            changed = true;
                        }
                    }
                    RewriteAction::AddNegatedIsSomeAndUnion {
                        target,
                        scrut,
                        binder,
                        pred,
                    } => {
                        if let (Some(tr), Some(np)) = (
                            self.add_node(ENode::Lit(AlgoLit::Bool(true))),
                            self.add_node(ENode::Unary(AlgoUnaryOp::Not, pred)),
                        ) && let Some(outer) = self.add_node(ENode::MapOr(scrut, tr, binder, np))
                            && self.union(target, outer)
                        {
                            changed = true;
                        }
                    }
                    RewriteAction::AddIterDualAndUnion {
                        target,
                        to_all,
                        iter,
                        binder,
                        pred,
                    } => {
                        if let Some(np) = self.add_node(ENode::Unary(AlgoUnaryOp::Not, pred)) {
                            let dual = if to_all {
                                ENode::IterAll(iter, binder, np)
                            } else {
                                ENode::IterAny(iter, binder, np)
                            };
                            if let Some(outer) = self.add_node(dual)
                                && self.union(target, outer)
                            {
                                changed = true;
                            }
                        }
                    }
                    RewriteAction::AddLeftAssocAndUnion {
                        target,
                        op,
                        a,
                        b,
                        c,
                    } => {
                        if let Some(ab) = self.add_node(ENode::Binary(op, a, b))
                            && let Some(outer) = self.add_node(ENode::Binary(op, ab, c))
                            && self.union(target, outer)
                        {
                            changed = true;
                        }
                    }
                    RewriteAction::AddIfFlipBinaryAndUnion {
                        target,
                        cond_node,
                        then_e,
                        else_e,
                    } => {
                        if let Some(nc) = self.add_node(cond_node)
                            && let Some(outer) = self.add_node(ENode::If(nc, then_e, else_e))
                            && self.union(target, outer)
                        {
                            changed = true;
                        }
                    }
                    RewriteAction::AddIfFlipDeMorganAndUnion {
                        target,
                        dual_op,
                        a,
                        b,
                        then_e,
                        else_e,
                    } => {
                        if let (Some(na), Some(nb)) = (
                            self.add_node(ENode::Unary(AlgoUnaryOp::Not, a)),
                            self.add_node(ENode::Unary(AlgoUnaryOp::Not, b)),
                        ) && let Some(nc) = self.add_node(ENode::Binary(dual_op, na, nb))
                            && let Some(outer) = self.add_node(ENode::If(nc, then_e, else_e))
                            && self.union(target, outer)
                        {
                            changed = true;
                        }
                    }
                }
                if self.node_count >= MAX_ENODES {
                    break;
                }
            }

            self.rebuild();
            if !changed && self.node_count == before_nodes {
                break;
            }
            if self.node_count >= MAX_ENODES {
                break;
            }
        }
    }

    fn class_has_bool(&self, id: EClassId, expected: bool) -> bool {
        let root = self.find_const(id);
        self.classes
            .get(&root)
            .is_some_and(|nodes| nodes.contains(&ENode::Lit(AlgoLit::Bool(expected))))
    }

    fn class_has_int(&self, id: EClassId, expected: i128) -> bool {
        let root = self.find_const(id);
        self.classes
            .get(&root)
            .is_some_and(|nodes| nodes.contains(&ENode::Lit(AlgoLit::Int(expected))))
    }

    fn class_has_bound(&self, id: EClassId, binder: usize) -> bool {
        let root = self.find_const(id);
        self.classes
            .get(&root)
            .is_some_and(|nodes| nodes.contains(&ENode::Bound(binder)))
    }

    fn class_has_len(&self, id: EClassId) -> bool {
        let root = self.find_const(id);
        self.classes
            .get(&root)
            .is_some_and(|nodes| nodes.iter().any(|n| matches!(n, ENode::Len(_))))
    }

    fn collect_rewrites(&self) -> Vec<RewriteAction> {
        let mut actions = Vec::new();
        for (&cid, nodes) in &self.classes {
            for node in nodes {
                match *node {
                    ENode::Binary(op, a, b) => {
                        if op.is_commutative() && a != b {
                            actions.push(RewriteAction::AddAndUnion(cid, ENode::Binary(op, b, a)));
                        }
                        if let Some(flipped) = op.flip_cmp() {
                            actions.push(RewriteAction::AddAndUnion(
                                cid,
                                ENode::Binary(flipped, b, a),
                            ));
                        }
                        if op == AlgoBinOp::And {
                            if self.class_has_bool(b, true) {
                                actions.push(RewriteAction::UnionClasses(cid, a));
                            }
                            if self.class_has_bool(a, true) {
                                actions.push(RewriteAction::UnionClasses(cid, b));
                            }
                            // Left-associativity normalization: `a && (b && c)` -> `(a && b) && c`
                            if let Some(bnodes) = self.classes.get(&self.find_const(b)) {
                                for bn in bnodes {
                                    if let ENode::Binary(AlgoBinOp::And, b1, b2) = *bn {
                                        actions.push(RewriteAction::AddLeftAssocAndUnion {
                                            target: cid,
                                            op: AlgoBinOp::And,
                                            a,
                                            b: b1,
                                            c: b2,
                                        });
                                    }
                                }
                            }
                            self.collect_demorgan_reverse(cid, a, b, AlgoBinOp::Or, &mut actions);
                            self.collect_lower_hex_and(cid, a, b, &mut actions);
                            self.collect_ascii_range_and(cid, a, b, &mut actions);
                        }
                        if op == AlgoBinOp::Or {
                            if self.class_has_bool(b, false) {
                                actions.push(RewriteAction::UnionClasses(cid, a));
                            }
                            if self.class_has_bool(a, false) {
                                actions.push(RewriteAction::UnionClasses(cid, b));
                            }
                            // Left-associativity normalization: `a || (b || c)` -> `(a || b) || c`
                            if let Some(bnodes) = self.classes.get(&self.find_const(b)) {
                                for bn in bnodes {
                                    if let ENode::Binary(AlgoBinOp::Or, b1, b2) = *bn {
                                        actions.push(RewriteAction::AddLeftAssocAndUnion {
                                            target: cid,
                                            op: AlgoBinOp::Or,
                                            a,
                                            b: b1,
                                            c: b2,
                                        });
                                    }
                                }
                            }
                            self.collect_demorgan_reverse(cid, a, b, AlgoBinOp::And, &mut actions);
                            self.collect_ascii_pred_or(cid, a, b, &mut actions);
                            self.collect_byte_set_or(cid, a, b, &mut actions);
                        }
                        if op == AlgoBinOp::Eq {
                            let rb = self.find_const(b);
                            if let Some(bnodes) = self.classes.get(&rb) {
                                for bn in bnodes {
                                    if let ENode::Lit(AlgoLit::Byte(bv)) = *bn {
                                        actions.push(RewriteAction::AddAndUnion(
                                            cid,
                                            ENode::ByteSetContains(a, vec![bv]),
                                        ));
                                    }
                                }
                            }
                        }
                        // Unsigned `len()` non-empty / empty normalizations:
                        // `len > 0` == `len >= 1` == `len != 0`; `len < 1` == `len <= 0` == `len == 0`
                        if self.class_has_len(a) {
                            if op == AlgoBinOp::Gt && self.class_has_int(b, 0) {
                                actions.push(RewriteAction::AddBinaryWithRightLitAndUnion {
                                    target: cid,
                                    op: AlgoBinOp::Ge,
                                    lhs: a,
                                    rhs_lit: AlgoLit::Int(1),
                                });
                                actions.push(RewriteAction::AddBinaryWithRightLitAndUnion {
                                    target: cid,
                                    op: AlgoBinOp::Ne,
                                    lhs: a,
                                    rhs_lit: AlgoLit::Int(0),
                                });
                            } else if op == AlgoBinOp::Ge && self.class_has_int(b, 1) {
                                actions.push(RewriteAction::AddBinaryWithRightLitAndUnion {
                                    target: cid,
                                    op: AlgoBinOp::Ne,
                                    lhs: a,
                                    rhs_lit: AlgoLit::Int(0),
                                });
                            } else if op == AlgoBinOp::Ne && self.class_has_int(b, 0) {
                                actions.push(RewriteAction::AddBinaryWithRightLitAndUnion {
                                    target: cid,
                                    op: AlgoBinOp::Ge,
                                    lhs: a,
                                    rhs_lit: AlgoLit::Int(1),
                                });
                            } else if (op == AlgoBinOp::Lt && self.class_has_int(b, 1))
                                || (op == AlgoBinOp::Le && self.class_has_int(b, 0))
                            {
                                actions.push(RewriteAction::AddBinaryWithRightLitAndUnion {
                                    target: cid,
                                    op: AlgoBinOp::Eq,
                                    lhs: a,
                                    rhs_lit: AlgoLit::Int(0),
                                });
                            }
                        }
                    }
                    ENode::MapOr(scrut, def, binder, body) => {
                        if self.class_has_bool(def, false) {
                            actions.push(RewriteAction::AddAndUnion(
                                cid,
                                ENode::OptionIsSomeAnd(scrut, binder, body),
                            ));
                        }
                        if self.class_has_bound(body, binder) {
                            actions.push(RewriteAction::AddAndUnion(
                                cid,
                                ENode::OptionUnwrapOr(scrut, def),
                            ));
                        }
                        let rs = self.find_const(scrut);
                        if let Some(snodes) = self.classes.get(&rs) {
                            for sn in snodes {
                                if let ENode::ResultOk(inner_res) = *sn {
                                    actions.push(RewriteAction::AddAndUnion(
                                        cid,
                                        ENode::MapOr(inner_res, def, binder, body),
                                    ));
                                }
                            }
                        }
                    }
                    ENode::OptionIsSomeAnd(opt, binder, pred) => {
                        let ro = self.find_const(opt);
                        if let Some(onodes) = self.classes.get(&ro) {
                            for on in onodes {
                                if let ENode::ResultOk(inner_res) = *on {
                                    actions.push(RewriteAction::AddAndUnion(
                                        cid,
                                        ENode::OptionIsSomeAnd(inner_res, binder, pred),
                                    ));
                                }
                            }
                        }
                    }
                    ENode::OptionUnwrapOr(opt, def) => {
                        let ro = self.find_const(opt);
                        if let Some(onodes) = self.classes.get(&ro) {
                            for on in onodes {
                                if let ENode::ResultOk(inner_res) = *on {
                                    actions.push(RewriteAction::AddAndUnion(
                                        cid,
                                        ENode::OptionUnwrapOr(inner_res, def),
                                    ));
                                }
                            }
                        }
                    }
                    ENode::Unary(AlgoUnaryOp::Not, x) => {
                        let rx = self.find_const(x);
                        if let Some(x_nodes) = self.classes.get(&rx) {
                            for xn in x_nodes {
                                match *xn {
                                    // Double negation: Not(Not(a)) == a
                                    ENode::Unary(AlgoUnaryOp::Not, a) => {
                                        actions.push(RewriteAction::UnionClasses(cid, a));
                                    }
                                    // Constant folding
                                    ENode::Lit(AlgoLit::Bool(v)) => {
                                        actions.push(RewriteAction::AddAndUnion(
                                            cid,
                                            ENode::Lit(AlgoLit::Bool(!v)),
                                        ));
                                    }
                                    // De Morgan & comparison negation
                                    ENode::Binary(AlgoBinOp::And, a, b) => {
                                        actions.push(RewriteAction::AddNestedAndUnion {
                                            target: cid,
                                            op: AlgoBinOp::Or,
                                            left_inner: ENode::Unary(AlgoUnaryOp::Not, a),
                                            right_inner: ENode::Unary(AlgoUnaryOp::Not, b),
                                        });
                                    }
                                    ENode::Binary(AlgoBinOp::Or, a, b) => {
                                        actions.push(RewriteAction::AddNestedAndUnion {
                                            target: cid,
                                            op: AlgoBinOp::And,
                                            left_inner: ENode::Unary(AlgoUnaryOp::Not, a),
                                            right_inner: ENode::Unary(AlgoUnaryOp::Not, b),
                                        });
                                    }
                                    ENode::Binary(cmp, a, b) => {
                                        if let Some(neg_cmp) = cmp.negate_cmp() {
                                            actions.push(RewriteAction::AddAndUnion(
                                                cid,
                                                ENode::Binary(neg_cmp, a, b),
                                            ));
                                        }
                                    }
                                    // `!(s.map_or(d, |v| body))` == `s.map_or(!d, |v| !body)`
                                    ENode::MapOr(s, d, b, body) => {
                                        actions.push(RewriteAction::AddNegatedMapOrAndUnion {
                                            target: cid,
                                            scrut: s,
                                            default: d,
                                            binder: b,
                                            body,
                                        });
                                    }
                                    // `!(opt.is_some_and(|v| pred))` == `opt.map_or(true, |v| !pred)`
                                    ENode::OptionIsSomeAnd(s, b, pred) => {
                                        actions.push(RewriteAction::AddNegatedIsSomeAndUnion {
                                            target: cid,
                                            scrut: s,
                                            binder: b,
                                            pred,
                                        });
                                    }
                                    // Iterator duality:
                                    // Not(IterAny(it, v, p)) == IterAll(it, v, Not(p))
                                    // Not(IterAll(it, v, p)) == IterAny(it, v, Not(p))
                                    ENode::IterAny(it, v, pred_class) => {
                                        let rp = self.find_const(pred_class);
                                        let mut peeled = false;
                                        if let Some(p_nodes) = self.classes.get(&rp) {
                                            for pn in p_nodes {
                                                if let ENode::Unary(AlgoUnaryOp::Not, p) = *pn {
                                                    peeled = true;
                                                    actions.push(RewriteAction::AddAndUnion(
                                                        cid,
                                                        ENode::IterAll(it, v, p),
                                                    ));
                                                }
                                            }
                                        }
                                        if !peeled {
                                            actions.push(RewriteAction::AddIterDualAndUnion {
                                                target: cid,
                                                to_all: true,
                                                iter: it,
                                                binder: v,
                                                pred: pred_class,
                                            });
                                        }
                                    }
                                    ENode::IterAll(it, v, pred_class) => {
                                        let rp = self.find_const(pred_class);
                                        let mut peeled = false;
                                        if let Some(p_nodes) = self.classes.get(&rp) {
                                            for pn in p_nodes {
                                                if let ENode::Unary(AlgoUnaryOp::Not, p) = *pn {
                                                    peeled = true;
                                                    actions.push(RewriteAction::AddAndUnion(
                                                        cid,
                                                        ENode::IterAny(it, v, p),
                                                    ));
                                                }
                                            }
                                        }
                                        if !peeled {
                                            actions.push(RewriteAction::AddIterDualAndUnion {
                                                target: cid,
                                                to_all: false,
                                                iter: it,
                                                binder: v,
                                                pred: pred_class,
                                            });
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    ENode::IterAny(it, v, pred_class) => {
                        let rp = self.find_const(pred_class);
                        if let Some(p_nodes) = self.classes.get(&rp) {
                            for pn in p_nodes {
                                if let ENode::Unary(AlgoUnaryOp::Not, inner_p) = *pn {
                                    actions.push(RewriteAction::AddUnaryOfBinaryAndUnion {
                                        target: cid,
                                        unary: AlgoUnaryOp::Not,
                                        inner: ENode::IterAll(it, v, inner_p),
                                    });
                                }
                            }
                        }
                    }
                    ENode::IterAll(it, v, pred_class) => {
                        let rp = self.find_const(pred_class);
                        if let Some(p_nodes) = self.classes.get(&rp) {
                            for pn in p_nodes {
                                if let ENode::Unary(AlgoUnaryOp::Not, inner_p) = *pn {
                                    actions.push(RewriteAction::AddUnaryOfBinaryAndUnion {
                                        target: cid,
                                        unary: AlgoUnaryOp::Not,
                                        inner: ENode::IterAny(it, v, inner_p),
                                    });
                                }
                            }
                        }
                    }
                    ENode::If(c, t, e) => {
                        let t_true = self.class_has_bool(t, true);
                        let t_false = self.class_has_bool(t, false);
                        let e_true = self.class_has_bool(e, true);
                        let e_false = self.class_has_bool(e, false);
                        if t_true && e_false {
                            actions.push(RewriteAction::UnionClasses(cid, c));
                        } else if t_false && e_true {
                            actions.push(RewriteAction::AddAndUnion(
                                cid,
                                ENode::Unary(AlgoUnaryOp::Not, c),
                            ));
                        } else if t_true {
                            actions.push(RewriteAction::AddAndUnion(
                                cid,
                                ENode::Binary(AlgoBinOp::Or, c, e),
                            ));
                        } else if e_false {
                            actions.push(RewriteAction::AddAndUnion(
                                cid,
                                ENode::Binary(AlgoBinOp::And, c, t),
                            ));
                        }
                        // Branch-flip under negation / comparison negation / De Morgan:
                        // `if !c { t } else { e }` == `if c { e } else { t }`
                        let rc = self.find_const(c);
                        if let Some(cnodes) = self.classes.get(&rc) {
                            for cn in cnodes {
                                match *cn {
                                    ENode::Unary(AlgoUnaryOp::Not, inner_c) => {
                                        actions.push(RewriteAction::AddAndUnion(
                                            cid,
                                            ENode::If(inner_c, e, t),
                                        ));
                                    }
                                    ENode::Binary(AlgoBinOp::Or, a, b) => {
                                        actions.push(RewriteAction::AddIfFlipDeMorganAndUnion {
                                            target: cid,
                                            dual_op: AlgoBinOp::And,
                                            a,
                                            b,
                                            then_e: e,
                                            else_e: t,
                                        });
                                    }
                                    ENode::Binary(AlgoBinOp::And, a, b) => {
                                        actions.push(RewriteAction::AddIfFlipDeMorganAndUnion {
                                            target: cid,
                                            dual_op: AlgoBinOp::Or,
                                            a,
                                            b,
                                            then_e: e,
                                            else_e: t,
                                        });
                                    }
                                    ENode::Binary(cmp, a, b) => {
                                        if let Some(neg_cmp) = cmp.negate_cmp() {
                                            actions.push(RewriteAction::AddIfFlipBinaryAndUnion {
                                                target: cid,
                                                cond_node: ENode::Binary(neg_cmp, a, b),
                                                then_e: e,
                                                else_e: t,
                                            });
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        actions
    }

    fn collect_demorgan_reverse(
        &self,
        cid: EClassId,
        a: EClassId,
        b: EClassId,
        dual_op: AlgoBinOp,
        actions: &mut Vec<RewriteAction>,
    ) {
        let ra = self.find_const(a);
        let rb = self.find_const(b);
        let (Some(anodes), Some(bnodes)) = (self.classes.get(&ra), self.classes.get(&rb)) else {
            return;
        };
        for an in anodes {
            let ENode::Unary(AlgoUnaryOp::Not, inner_a) = *an else {
                continue;
            };
            for bn in bnodes {
                let ENode::Unary(AlgoUnaryOp::Not, inner_b) = *bn else {
                    continue;
                };
                actions.push(RewriteAction::AddUnaryOfBinaryAndUnion {
                    target: cid,
                    unary: AlgoUnaryOp::Not,
                    inner: ENode::Binary(dual_op, inner_a, inner_b),
                });
            }
        }
    }

    fn collect_lower_hex_and(
        &self,
        cid: EClassId,
        a: EClassId,
        b: EClassId,
        actions: &mut Vec<RewriteAction>,
    ) {
        let ra = self.find_const(a);
        let rb = self.find_const(b);
        let (Some(anodes), Some(bnodes)) = (self.classes.get(&ra), self.classes.get(&rb)) else {
            return;
        };
        for an in anodes {
            let ENode::IsAsciiHexDigit(subj_a) = *an else {
                continue;
            };
            for bn in bnodes {
                let ENode::Unary(AlgoUnaryOp::Not, not_arg) = *bn else {
                    continue;
                };
                let r_not = self.find_const(not_arg);
                if let Some(not_nodes) = self.classes.get(&r_not) {
                    for nn in not_nodes {
                        if let ENode::IsAsciiUppercase(subj_b) = *nn
                            && self.find_const(subj_a) == self.find_const(subj_b)
                        {
                            actions.push(RewriteAction::AddAndUnion(
                                cid,
                                ENode::IsAsciiLowerHex(subj_a),
                            ));
                        }
                    }
                }
            }
        }
    }

    fn collect_ascii_range_and(
        &self,
        cid: EClassId,
        a: EClassId,
        b: EClassId,
        actions: &mut Vec<RewriteAction>,
    ) {
        let ra = self.find_const(a);
        let rb = self.find_const(b);
        let (Some(anodes), Some(bnodes)) = (self.classes.get(&ra), self.classes.get(&rb)) else {
            return;
        };
        for an in anodes {
            let ENode::Binary(AlgoBinOp::Ge, subj_a, lo_cls) = *an else {
                continue;
            };
            let Some(lo_nodes) = self.classes.get(&self.find_const(lo_cls)) else {
                continue;
            };
            for bn in bnodes {
                let ENode::Binary(AlgoBinOp::Le, subj_b, hi_cls) = *bn else {
                    continue;
                };
                if self.find_const(subj_a) != self.find_const(subj_b) {
                    continue;
                }
                let Some(hi_nodes) = self.classes.get(&self.find_const(hi_cls)) else {
                    continue;
                };
                for lo_n in lo_nodes {
                    for hi_n in hi_nodes {
                        match (lo_n, hi_n) {
                            (ENode::Lit(AlgoLit::Byte(b'0')), ENode::Lit(AlgoLit::Byte(b'9')))
                            | (ENode::Lit(AlgoLit::Char('0')), ENode::Lit(AlgoLit::Char('9'))) => {
                                actions.push(RewriteAction::AddAndUnion(
                                    cid,
                                    ENode::IsAsciiDigit(subj_a),
                                ));
                            }
                            (ENode::Lit(AlgoLit::Byte(b'a')), ENode::Lit(AlgoLit::Byte(b'z')))
                            | (ENode::Lit(AlgoLit::Char('a')), ENode::Lit(AlgoLit::Char('z'))) => {
                                actions.push(RewriteAction::AddAndUnion(
                                    cid,
                                    ENode::IsAsciiLowercase(subj_a),
                                ));
                            }
                            (ENode::Lit(AlgoLit::Byte(b'A')), ENode::Lit(AlgoLit::Byte(b'Z')))
                            | (ENode::Lit(AlgoLit::Char('A')), ENode::Lit(AlgoLit::Char('Z'))) => {
                                actions.push(RewriteAction::AddAndUnion(
                                    cid,
                                    ENode::IsAsciiUppercase(subj_a),
                                ));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    fn collect_ascii_pred_or(
        &self,
        cid: EClassId,
        a: EClassId,
        b: EClassId,
        actions: &mut Vec<RewriteAction>,
    ) {
        let ra = self.find_const(a);
        let rb = self.find_const(b);
        let (Some(anodes), Some(bnodes)) = (self.classes.get(&ra), self.classes.get(&rb)) else {
            return;
        };
        for an in anodes {
            for bn in bnodes {
                match (an, bn) {
                    (&ENode::IsAsciiUppercase(sa), &ENode::IsAsciiLowercase(sb))
                        if self.find_const(sa) == self.find_const(sb) =>
                    {
                        actions.push(RewriteAction::AddAndUnion(
                            cid,
                            ENode::IsAsciiAlphabetic(sa),
                        ));
                    }
                    (&ENode::IsAsciiAlphabetic(sa), &ENode::IsAsciiDigit(sb))
                        if self.find_const(sa) == self.find_const(sb) =>
                    {
                        actions.push(RewriteAction::AddAndUnion(
                            cid,
                            ENode::IsAsciiAlphanumeric(sa),
                        ));
                    }
                    _ => {}
                }
            }
        }
    }

    fn collect_byte_set_or(
        &self,
        cid: EClassId,
        a: EClassId,
        b: EClassId,
        actions: &mut Vec<RewriteAction>,
    ) {
        let ra = self.find_const(a);
        let rb = self.find_const(b);
        let (Some(anodes), Some(bnodes)) = (self.classes.get(&ra), self.classes.get(&rb)) else {
            return;
        };
        for an in anodes {
            let ENode::ByteSetContains(subj_a, set_a) = an else {
                continue;
            };
            for bn in bnodes {
                let ENode::ByteSetContains(subj_b, set_b) = bn else {
                    continue;
                };
                if self.find_const(*subj_a) != self.find_const(*subj_b) {
                    continue;
                }
                let mut merged: BTreeSet<u8> = set_a.iter().copied().collect();
                merged.extend(set_b.iter().copied());
                let vec: Vec<u8> = merged.into_iter().collect();
                actions.push(RewriteAction::AddAndUnion(
                    cid,
                    ENode::ByteSetContains(*subj_a, vec),
                ));
            }
        }
    }

    /// Extract the smallest (by `(ast_size, canonical_string)`) canonical term for `root`
    /// and its BLAKE3 hex fingerprint.
    pub fn extract_canonical(&self, root: EClassId) -> Option<(String, String)> {
        let mut best: BTreeMap<EClassId, (usize, String)> = BTreeMap::new();
        let max_passes = self.classes.len().saturating_add(2);

        for _ in 0..max_passes {
            let mut updated = false;
            for (&cid, nodes) in &self.classes {
                for node in nodes {
                    let Some(candidate) = format_enode_with_best(node, self, &best) else {
                        continue;
                    };
                    let replace = match best.get(&cid) {
                        None => true,
                        Some(cur) => candidate < *cur,
                    };
                    if replace {
                        best.insert(cid, candidate);
                        updated = true;
                    }
                }
            }
            if !updated {
                break;
            }
        }

        let canon = best.get(&self.find_const(root))?.1.clone();
        let hash = blake3::hash(canon.as_bytes()).to_hex().to_string();
        Some((canon, hash))
    }
}

fn format_enode_with_best(
    node: &ENode,
    eg: &AlgoEGraph,
    best: &BTreeMap<EClassId, (usize, String)>,
) -> Option<(usize, String)> {
    let get = |id: EClassId| -> Option<&(usize, String)> { best.get(&eg.find_const(id)) };
    match node {
        ENode::Param(i) => Some((1, format!("$P{i}"))),
        ENode::Bound(i) => Some((1, format!("$B{i}"))),
        ENode::Free(s) => Some((1, format!("free({s})"))),
        ENode::Lit(l) => Some((1, format_lit(l))),
        ENode::Unary(op, a) => {
            let (ca, sa) = get(*a)?;
            let name = match op {
                AlgoUnaryOp::Not => "not",
                AlgoUnaryOp::Neg => "neg",
            };
            Some((1 + ca, format!("({name} {sa})")))
        }
        ENode::Binary(op, a, b) => {
            let (ca, sa) = get(*a)?;
            let (cb, sb) = get(*b)?;
            Some((1 + ca + cb, format!("({} {sa} {sb})", op.name())))
        }
        ENode::IterAll(it, binder, p) => {
            let (ci, si) = get(*it)?;
            let (cp, sp) = get(*p)?;
            Some((1 + ci + cp, format!("(iter_all {si} $B{binder} {sp})")))
        }
        ENode::IterAny(it, binder, p) => {
            let (ci, si) = get(*it)?;
            let (cp, sp) = get(*p)?;
            Some((1 + ci + cp, format!("(iter_any {si} $B{binder} {sp})")))
        }
        ENode::IterFold(it, init, acc, item, body) => {
            let (ci, si) = get(*it)?;
            let (cn, sn) = get(*init)?;
            let (cb, sb) = get(*body)?;
            Some((
                1 + ci + cn + cb,
                format!("(iter_fold {si} {sn} $B{acc} $B{item} {sb})"),
            ))
        }
        ENode::Bytes(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(bytes {sa})")))
        }
        ENode::Chars(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(chars {sa})")))
        }
        ENode::SplitByte(a, sep) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(split_byte {sa} {sep})")))
        }
        ENode::Len(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(len {sa})")))
        }
        ENode::SliceFirst(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(slice_first {sa})")))
        }
        ENode::SliceTail(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(slice_tail {sa})")))
        }
        ENode::SliceGetTail(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(slice_get_tail {sa})")))
        }
        ENode::SliceIndexZero(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(slice_index_zero {sa})")))
        }
        ENode::IsAsciiLowerHex(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_lower_hex {sa})")))
        }
        ENode::IsAsciiHexDigit(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_hexdigit {sa})")))
        }
        ENode::IsAsciiDigit(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_digit {sa})")))
        }
        ENode::IsAsciiUppercase(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_uppercase {sa})")))
        }
        ENode::IsAsciiLowercase(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_lowercase {sa})")))
        }
        ENode::IsAsciiAlphabetic(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_alphabetic {sa})")))
        }
        ENode::IsAsciiAlphanumeric(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_alphanumeric {sa})")))
        }
        ENode::IsAsciiControl(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_control {sa})")))
        }
        ENode::IsAsciiWhitespace(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_whitespace {sa})")))
        }
        ENode::IsAsciiGraphic(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_graphic {sa})")))
        }
        ENode::IsAsciiPunctuation(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(is_ascii_punctuation {sa})")))
        }
        ENode::ByteSetContains(a, bytes) => {
            let (ca, sa) = get(*a)?;
            let rendered_bytes: Vec<String> = bytes.iter().map(u8::to_string).collect();
            Some((
                1 + ca,
                format!("(byte_set_contains {sa} [{}])", rendered_bytes.join(",")),
            ))
        }
        ENode::Contains(a, b) => {
            let (ca, sa) = get(*a)?;
            let (cb, sb) = get(*b)?;
            Some((1 + ca + cb, format!("(contains {sa} {sb})")))
        }
        ENode::IntTryFrom(target, a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(int_try_from {target} {sa})")))
        }
        ENode::ResultOk(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(result_ok {sa})")))
        }
        ENode::MapOr(s, d, binder, body) => {
            let (cs, ss) = get(*s)?;
            let (cd, sd) = get(*d)?;
            let (cb, sb) = get(*body)?;
            Some((
                1 + cs + cd + cb,
                format!("(map_or {ss} {sd} $B{binder} {sb})"),
            ))
        }
        ENode::OptionIsSomeAnd(o, binder, p) => {
            let (co, so) = get(*o)?;
            let (cp, sp) = get(*p)?;
            Some((
                1 + co + cp,
                format!("(opt_is_some_and {so} $B{binder} {sp})"),
            ))
        }
        ENode::OptionUnwrapOr(o, d) => {
            let (co, so) = get(*o)?;
            let (cd, sd) = get(*d)?;
            Some((1 + co + cd, format!("(opt_unwrap_or {so} {sd})")))
        }
        ENode::StripPrefix(a, b) => {
            let (ca, sa) = get(*a)?;
            let (cb, sb) = get(*b)?;
            Some((1 + ca + cb, format!("(strip_prefix {sa} {sb})")))
        }
        ENode::Field(a, name) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(field {sa} {name})")))
        }
        ENode::Struct(name, fields) => {
            let mut cost = 1usize;
            let mut rendered = format!("(struct {name}");
            for (fname, fid) in fields {
                let (cf, sf) = get(*fid)?;
                cost += cf;
                let _ = write!(rendered, " ({fname} {sf})");
            }
            rendered.push(')');
            Some((cost, rendered))
        }
        ENode::If(c, t, e) => {
            let (cc, sc) = get(*c)?;
            let (ct, st) = get(*t)?;
            let (ce, se) = get(*e)?;
            Some((1 + cc + ct + ce, format!("(if {sc} {st} {se})")))
        }
        ENode::Call(name, args) => {
            let mut cost = 1usize;
            let mut rendered = format!("(call {name}");
            for arg in args {
                let (ca, sa) = get(*arg)?;
                cost += ca;
                let _ = write!(rendered, " {sa}");
            }
            rendered.push(')');
            Some((cost, rendered))
        }
    }
}

fn format_lit(lit: &AlgoLit) -> String {
    match lit {
        AlgoLit::Unit => "unit".to_owned(),
        AlgoLit::Bool(b) => format!("bool({b})"),
        AlgoLit::Int(i) => format!("int({i})"),
        AlgoLit::Char(c) => format!("char({c:?})"),
        AlgoLit::Byte(b) => format!("byte({b})"),
        AlgoLit::Str(s) => format!("str({s:?})"),
        AlgoLit::ByteStr(bs) => format!("bstr({bs:?})"),
    }
}

/// Saturate `expr` in a bounded [`AlgoEGraph`] and return `(canonical_ir, blake3_hex_hash)`.
pub fn canonicalize_algo_expr(expr: &AlgoExpr) -> Option<(String, String)> {
    let mut eg = AlgoEGraph::new();
    let root = eg.add_expr(expr)?;
    eg.saturate();
    eg.extract_canonical(root)
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/// Return whether two pure Rust functions are algorithmically equivalent under bounded
/// e-graph equality saturation.
pub fn are_algorithmically_equivalent(left: &syn::ItemFn, right: &syn::ItemFn) -> bool {
    if left.sig.inputs.len() != right.sig.inputs.len() {
        return false;
    }
    let Some(left_ir) = lower_item_fn(left) else {
        return false;
    };
    let Some(right_ir) = lower_item_fn(right) else {
        return false;
    };
    let Some((_, left_hash)) = canonicalize_algo_expr(&left_ir) else {
        return false;
    };
    let Some((_, right_hash)) = canonicalize_algo_expr(&right_ir) else {
        return false;
    };
    left_hash == right_hash
}

/// A pair of functions proven algorithmically equivalent by bounded e-graph saturation.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AlgoEquivalenceMatch {
    pub left_repo: String,
    pub left_path: String,
    pub left_symbol: String,
    pub left_line: usize,
    pub right_repo: String,
    pub right_path: String,
    pub right_symbol: String,
    pub right_line: usize,
    pub canonical_ir: String,
    pub syntactic_match: bool,
    pub proof_test: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vermilion_proof: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_proof: Option<String>,
}

/// One indexed pure Rust function returned in equivalence groups by
/// [`group_indexed_algo_functions`].
pub struct IndexedAlgoFn {
    pub(crate) repo: String,
    pub(crate) path: String,
    pub(crate) symbol: String,
    pub(crate) line: usize,
    pub(crate) line_count: usize,
    pub(crate) canonical_ir: String,
    pub(crate) algo_hash: String,
    pub(crate) exact_hash: Option<String>,
    pub(crate) item_fn: syn::ItemFn,
    pub(crate) lean_ctx: LeanSynthesisContext,
}

/// Pure, `Send + Sync` per-file indexed function record produced by
/// [`index_algo_functions_in_file`] and grouped into [`IndexedAlgoFn`] equivalence classes
/// by [`group_indexed_algo_functions`].
pub struct IndexedAlgoEntry {
    pub(crate) param_count: usize,
    pub(crate) repo: String,
    pub(crate) path: String,
    pub(crate) symbol: String,
    pub(crate) line: usize,
    pub(crate) line_count: usize,
    pub(crate) canonical_ir: String,
    pub(crate) algo_hash: String,
    pub(crate) exact_hash: Option<String>,
    pub(crate) item_fn_tokens: String,
    pub(crate) consts: PrimitiveConstMap,
    pub(crate) helper_tokens: BTreeMap<String, String>,
    pub(crate) adts: FlatAdtMap,
}

struct CollectedAlgoFn {
    symbol: String,
    short_name: String,
    line: usize,
    self_type: Option<String>,
    item_fn: syn::ItemFn,
    consts: PrimitiveConstMap,
    adts: FlatAdtMap,
}

/// Index all pure non-test Rust functions (including pure inherent `impl` methods, associated
/// functions, and `impl TryFrom<&str>`) in a single `(repo, path, source)` file that lower to
/// [`AlgoExpr`] with at least `min_nodes` nodes.
///
/// The returned [`IndexedAlgoEntry`] records are pure owned values (`Send + Sync`) so callers
/// such as `vein-cli` may index files in parallel and merge them deterministically via
/// [`group_indexed_algo_functions`].
pub fn index_algo_functions_in_file(
    repo: &str,
    path: &str,
    source: &str,
    min_nodes: usize,
) -> Vec<IndexedAlgoEntry> {
    if crate::is_generated_source(source) {
        return Vec::new();
    }
    let Ok(file) = syn::parse_file(source) else {
        return Vec::new();
    };

    let extracted = extract_syn_file(&file, source.lines().count(), 1, 1);
    let mut exact_hashes: BTreeMap<(String, usize), String> = BTreeMap::new();
    for unit in extracted.units {
        let short_name = unit
            .symbol_name
            .rsplit("::")
            .next()
            .unwrap_or(&unit.symbol_name)
            .to_owned();
        exact_hashes.insert((short_name, unit.start_line), unit.strict_blake3);
    }

    let mut fns = Vec::new();
    let empty_consts = PrimitiveConstMap::new();
    let empty_adts = FlatAdtMap::new();
    collect_non_test_fns_with_context(&file.items, &empty_consts, &empty_adts, &mut fns);

    let mut helpers: BTreeMap<String, (usize, AlgoExpr)> = BTreeMap::new();
    let mut helper_asts: BTreeMap<String, syn::ItemFn> = BTreeMap::new();
    let empty_helpers = BTreeMap::new();
    for entry in &fns {
        if let Some(ir) = lower_item_fn_with_context(
            &entry.item_fn,
            &empty_helpers,
            &entry.consts,
            entry.self_type.as_deref(),
        ) && ir.node_count() <= 32
        {
            helpers.insert(entry.symbol.clone(), (entry.item_fn.sig.inputs.len(), ir));
            helper_asts.insert(entry.symbol.clone(), entry.item_fn.clone());
        }
    }

    let mut out = Vec::new();
    for entry in fns {
        let Some(ir) = lower_item_fn_with_context(
            &entry.item_fn,
            &helpers,
            &entry.consts,
            entry.self_type.as_deref(),
        ) else {
            continue;
        };
        if ir.node_count() < min_nodes {
            continue;
        }
        let Some((canonical_ir, algo_hash)) = canonicalize_algo_expr(&ir) else {
            continue;
        };
        let exact_hash = exact_hashes
            .get(&(entry.short_name.clone(), entry.line))
            .cloned();
        let param_count = entry.item_fn.sig.inputs.len();
        let fn_start_line = entry.item_fn.sig.fn_token.span.start().line;
        let fn_end_line = entry.item_fn.block.brace_token.span.close().end().line;
        let line_count = fn_end_line.saturating_sub(fn_start_line).saturating_add(1);
        let picked_helpers =
            collect_referenced_helpers(&entry.symbol, &entry.item_fn, &helper_asts);
        let helper_tokens: BTreeMap<String, String> = picked_helpers
            .into_iter()
            .map(|(name, helper_fn)| (name, helper_fn.to_token_stream().to_string()))
            .collect();
        let item_fn_tokens = entry.item_fn.to_token_stream().to_string();

        out.push(IndexedAlgoEntry {
            param_count,
            repo: repo.to_owned(),
            path: path.to_owned(),
            symbol: entry.symbol,
            line: entry.line,
            line_count,
            canonical_ir,
            algo_hash,
            exact_hash,
            item_fn_tokens,
            consts: entry.consts,
            helper_tokens,
            adts: entry.adts,
        });
    }

    out
}

/// Group per-file [`IndexedAlgoEntry`] records deterministically by `(param_count, algo_hash)`,
/// sorting members within every bucket by `(repo, path, line, symbol)`.
pub fn group_indexed_algo_functions(
    entries: Vec<IndexedAlgoEntry>,
) -> BTreeMap<(usize, String), Vec<IndexedAlgoFn>> {
    let mut groups: BTreeMap<(usize, String), Vec<IndexedAlgoFn>> = BTreeMap::new();

    for entry in entries {
        let Ok(item_fn) = syn::parse_str::<syn::ItemFn>(&entry.item_fn_tokens) else {
            continue;
        };
        let mut helpers = BTreeMap::new();
        for (name, tokens) in entry.helper_tokens {
            if let Ok(helper_fn) = syn::parse_str::<syn::ItemFn>(&tokens) {
                helpers.insert(name, helper_fn);
            }
        }
        let lean_ctx = LeanSynthesisContext::new(entry.consts, helpers).with_adts(entry.adts);
        groups
            .entry((entry.param_count, entry.algo_hash.clone()))
            .or_default()
            .push(IndexedAlgoFn {
                repo: entry.repo,
                path: entry.path,
                symbol: entry.symbol,
                line: entry.line,
                line_count: entry.line_count,
                canonical_ir: entry.canonical_ir,
                algo_hash: entry.algo_hash,
                exact_hash: entry.exact_hash,
                item_fn,
                lean_ctx,
            });
    }

    for members in groups.values_mut() {
        members.sort_by(|a, b| {
            (a.repo.as_str(), a.path.as_str(), a.line, a.symbol.as_str()).cmp(&(
                b.repo.as_str(),
                b.path.as_str(),
                b.line,
                b.symbol.as_str(),
            ))
        });
    }
    groups
}

/// Index all pure non-test Rust functions (including pure inherent `impl` methods, associated
/// functions, and `impl TryFrom<&str>`) across `sources` that lower to [`AlgoExpr`] with at least
/// `min_nodes` nodes, returning them grouped deterministically by `(param_count, algo_hash)`.
pub(crate) fn index_algo_functions(
    sources: &[(String, String, String)],
    min_nodes: usize,
) -> BTreeMap<(usize, String), Vec<IndexedAlgoFn>> {
    let mut entries = Vec::new();
    for (repo, path, source) in sources {
        entries.extend(index_algo_functions_in_file(repo, path, source, min_nodes));
    }
    group_indexed_algo_functions(entries)
}

fn collect_non_test_fns_with_context(
    items: &[syn::Item],
    outer_consts: &PrimitiveConstMap,
    outer_adts: &FlatAdtMap,
    out: &mut Vec<CollectedAlgoFn>,
) {
    let mut local_consts = outer_consts.clone();
    for (k, v) in collect_primitive_consts(items) {
        local_consts.insert(k, v);
    }
    let mut local_adts = outer_adts.clone();
    for (k, v) in collect_flat_adts(items) {
        local_adts.insert(k, v);
    }
    for item in items {
        match item {
            syn::Item::Fn(f) if !f.attrs.iter().any(is_test_attr) => {
                let name = f.sig.ident.to_string();
                out.push(CollectedAlgoFn {
                    symbol: name.clone(),
                    short_name: name,
                    line: f.sig.ident.span().start().line,
                    self_type: None,
                    item_fn: f.clone(),
                    consts: local_consts.clone(),
                    adts: local_adts.clone(),
                });
            }
            syn::Item::Mod(m) => {
                if m.attrs.iter().any(is_test_attr) {
                    continue;
                }
                if let Some((_, inner)) = &m.content {
                    collect_non_test_fns_with_context(inner, &local_consts, &local_adts, out);
                }
            }
            _ => {}
        }
    }
    for method in collect_pure_impl_methods(items) {
        out.push(CollectedAlgoFn {
            symbol: method.qualified_symbol,
            short_name: method.method_name,
            line: method.line,
            self_type: Some(method.type_name),
            item_fn: method.item_fn,
            consts: local_consts.clone(),
            adts: local_adts.clone(),
        });
    }
}

fn collect_called_helpers(
    block: &syn::Block,
    all_helpers: &BTreeMap<String, syn::ItemFn>,
) -> BTreeSet<String> {
    struct CalleeCollector<'a> {
        found: BTreeSet<String>,
        all_helpers: &'a BTreeMap<String, syn::ItemFn>,
    }
    impl<'ast> Visit<'ast> for CalleeCollector<'_> {
        fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
            if let syn::Expr::Path(ep) = strip_parens_and_refs(&node.func)
                && ep.qself.is_none()
            {
                let segs: Vec<String> = ep
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                if segs.len() == 1 || segs.len() == 2 {
                    self.found.insert(segs.join("::"));
                }
            }
            syn::visit::visit_expr_call(self, node);
        }

        fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
            let suffix = format!("::{}", node.method);
            for key in self.all_helpers.keys() {
                if key.ends_with(&suffix) {
                    self.found.insert(key.clone());
                }
            }
            syn::visit::visit_expr_method_call(self, node);
        }
    }
    let mut v = CalleeCollector {
        found: BTreeSet::new(),
        all_helpers,
    };
    v.visit_block(block);
    v.found
}

fn collect_referenced_helpers(
    root_symbol: &str,
    root_fn: &syn::ItemFn,
    all_helpers: &BTreeMap<String, syn::ItemFn>,
) -> BTreeMap<String, syn::ItemFn> {
    let mut picked: BTreeMap<String, syn::ItemFn> = BTreeMap::new();
    let mut frontier = collect_called_helpers(&root_fn.block, all_helpers);
    for _ in 0..MAX_HELPER_INLINE_DEPTH {
        let mut next = BTreeSet::new();
        for name in frontier {
            if name == root_symbol || picked.contains_key(&name) {
                continue;
            }
            if let Some(helper_fn) = all_helpers.get(&name) {
                next.extend(collect_called_helpers(&helper_fn.block, all_helpers));
                picked.insert(name, helper_fn.clone());
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }
    picked
}

fn delegate_call_for(callee: &str, target_fn: &syn::ItemFn) -> Option<String> {
    let mut arg_names = Vec::with_capacity(target_fn.sig.inputs.len());
    for input in &target_fn.sig.inputs {
        let syn::FnArg::Typed(pt) = input else {
            return None;
        };
        arg_names.push(simple_pat_ident(&pt.pat)?);
    }
    Some(format!("{callee}({})", arg_names.join(", ")))
}

/// Find all pairs of pure Rust functions in pre-indexed `groups` with identical e-graph
/// canonical `algo_hash`.
///
/// Results are deterministically ordered with AST-different (`syntactic_match == false`)
/// algorithmic matches first.
pub fn find_algorithmic_equivalences_from_groups(
    groups: BTreeMap<(usize, String), Vec<IndexedAlgoFn>>,
) -> Vec<AlgoEquivalenceMatch> {
    let mut matches = Vec::new();
    for members in groups.into_values() {
        if members.len() < 2 {
            continue;
        }

        for i in 0..members.len() {
            for j in (i + 1)..members.len() {
                let left = &members[i];
                let right = &members[j];
                if left.repo == right.repo
                    && left.path == right.path
                    && left.symbol == right.symbol
                    && left.line == right.line
                {
                    continue;
                }
                let syntactic_match =
                    left.exact_hash.is_some() && left.exact_hash == right.exact_hash;
                let proof_test =
                    delegate_call_for(&left.symbol, &right.item_fn).and_then(|call_expr| {
                        let short_hash = &left.algo_hash[..8.min(left.algo_hash.len())];
                        let mod_name = format!("vein_algo_proof_{short_hash}");
                        synthesize_differential_test(&right.item_fn, &call_expr, &mod_name)
                    });
                let vermilion_proof =
                    synthesize_vermilion_equiv_harness(&left.item_fn, &right.item_fn);
                let lean_proof = synthesize_lean_equiv_theorem_with_context(
                    &left.item_fn,
                    &right.item_fn,
                    &left.lean_ctx,
                    &right.lean_ctx,
                );

                matches.push(AlgoEquivalenceMatch {
                    left_repo: left.repo.clone(),
                    left_path: left.path.clone(),
                    left_symbol: left.symbol.clone(),
                    left_line: left.line,
                    right_repo: right.repo.clone(),
                    right_path: right.path.clone(),
                    right_symbol: right.symbol.clone(),
                    right_line: right.line,
                    canonical_ir: left.canonical_ir.clone(),
                    syntactic_match,
                    proof_test,
                    vermilion_proof,
                    lean_proof,
                });
            }
        }
    }

    matches.sort_by(|a, b| {
        (
            a.syntactic_match,
            a.left_repo.as_str(),
            a.left_path.as_str(),
            a.left_line,
            a.right_repo.as_str(),
            a.right_path.as_str(),
            a.right_line,
        )
            .cmp(&(
                b.syntactic_match,
                b.left_repo.as_str(),
                b.left_path.as_str(),
                b.left_line,
                b.right_repo.as_str(),
                b.right_path.as_str(),
                b.right_line,
            ))
    });
    matches
}

/// Scan `(repo, path, source)` tuples and return all pairs of pure Rust functions with
/// identical e-graph canonical `algo_hash` and at least `min_nodes` IR nodes.
///
/// Results are deterministically ordered with AST-different (`syntactic_match == false`)
/// algorithmic matches first.
pub fn find_algorithmic_equivalences(
    sources: &[(String, String, String)],
    min_nodes: usize,
) -> Vec<AlgoEquivalenceMatch> {
    let groups = index_algo_functions(sources, min_nodes);
    find_algorithmic_equivalences_from_groups(groups)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_fn(src: &str) -> syn::ItemFn {
        syn::parse_str::<syn::ItemFn>(src).expect("valid test fn")
    }

    #[test]
    fn imperative_for_loop_equals_functional_iter_all_hex() {
        let imp = parse_fn(
            r#"
            fn check_hex_loop(s: &str) -> bool {
                for b in s.bytes() {
                    if !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {
                        return false;
                    }
                }
                true
            }
            "#,
        );
        let func = parse_fn(
            r#"
            fn check_hex_all(input: &str) -> bool {
                input.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(&imp, &func));

        // Also verify via `find_algorithmic_equivalences` with helper inlining (`is_hex(b)`).
        let sources = vec![
            (
                "repo-a".to_owned(),
                "src/a.rs".to_owned(),
                r#"
                fn is_hex(b: u8) -> bool {
                    b.is_ascii_hexdigit() && !b.is_ascii_uppercase()
                }
                pub fn check_loop(s: &str) -> bool {
                    for b in s.bytes() {
                        if !is_hex(b) {
                            return false;
                        }
                    }
                    true
                }
                "#
                .to_owned(),
            ),
            (
                "repo-b".to_owned(),
                "src/b.rs".to_owned(),
                r#"
                pub fn check_all(s: &str) -> bool {
                    s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                }
                "#
                .to_owned(),
            ),
        ];
        let matches = find_algorithmic_equivalences(&sources, 3);
        let pair = matches
            .iter()
            .find(|m| m.left_symbol == "check_loop" && m.right_symbol == "check_all")
            .expect("expected check_loop == check_all match");
        assert!(!pair.syntactic_match);
        assert!(pair.proof_test.is_some());
    }

    #[test]
    fn imperative_fold_loop_equals_iter_fold() {
        let imp = parse_fn(
            r#"
            fn sum_loop(xs: &[u64]) -> u64 {
                let mut acc = 0u64;
                for x in xs {
                    acc = acc.wrapping_add(*x);
                }
                acc
            }
            "#,
        );
        let func = parse_fn(
            r#"
            fn sum_fold(values: &[u64]) -> u64 {
                values.iter().fold(0u64, |a, x| a.wrapping_add(*x))
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(&imp, &func));
    }

    #[test]
    fn demorgan_and_early_return_guard_chains_are_equivalent() {
        let guards = parse_fn(
            r#"
            fn is_sha256_guards(s: &str) -> bool {
                if s.len() != 64 {
                    return false;
                }
                for b in s.bytes() {
                    if !matches!(b, b'0'..=b'9' | b'a'..=b'f') {
                        return false;
                    }
                }
                true
            }
            "#,
        );
        let expr = parse_fn(
            r#"
            fn is_sha256_expr(digest: &str) -> bool {
                digest.bytes().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
                    && 64 == digest.len()
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(&guards, &expr));
    }

    #[test]
    fn iterator_all_any_duality_is_equivalent() {
        let all_fn = parse_fn(
            r#"
            fn all_hex(s: &str) -> bool {
                s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            }
            "#,
        );
        let not_any_not = parse_fn(
            r#"
            fn no_bad_hex(s: &str) -> bool {
                !s.bytes().any(|b| !matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(&all_fn, &not_any_not));
    }

    #[test]
    fn option_match_equals_is_some_and_and_unwrap_or() {
        let match_pred = parse_fn(
            r#"
            fn has_blake3_match(s: &str) -> bool {
                match s.strip_prefix("blake3:") {
                    Some(v) => v.len() == 64,
                    None => false,
                }
            }
            "#,
        );
        let combinator_pred = parse_fn(
            r#"
            fn has_blake3_comb(s: &str) -> bool {
                s.strip_prefix("blake3:").is_some_and(|rest| rest.len() == 64)
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(
            &match_pred,
            &combinator_pred
        ));

        let match_unwrap = parse_fn(
            r#"
            fn strip_or_self_match(s: &str) -> &str {
                match s.strip_prefix("v") {
                    Some(v) => v,
                    None => s,
                }
            }
            "#,
        );
        let comb_unwrap = parse_fn(
            r#"
            fn strip_or_self_comb(s: &str) -> &str {
                s.strip_prefix("v").unwrap_or(s)
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(&match_unwrap, &comb_unwrap));
    }

    #[test]
    fn negative_tests_differing_bounds_all_vs_any_and_non_commutative_sub() {
        let len_64 = parse_fn("fn f(s: &str) -> bool { if s.len() != 64 { return false; } true }");
        let len_32 = parse_fn("fn g(s: &str) -> bool { if s.len() != 32 { return false; } true }");
        assert!(!are_algorithmically_equivalent(&len_64, &len_32));

        let all_fn = parse_fn("fn f(s: &str) -> bool { s.bytes().all(|b| b == b'a') }");
        let any_fn = parse_fn("fn g(s: &str) -> bool { s.bytes().any(|b| b == b'a') }");
        assert!(!are_algorithmically_equivalent(&all_fn, &any_fn));

        let sub_ab = parse_fn("fn f(a: i64, b: i64) -> i64 { a - b }");
        let sub_ba = parse_fn("fn g(a: i64, b: i64) -> i64 { b - a }");
        assert!(!are_algorithmically_equivalent(&sub_ab, &sub_ba));

        // Commutative Add MUST still match.
        let add_ab = parse_fn("fn f(a: i64, b: i64) -> i64 { a + b }");
        let add_ba = parse_fn("fn g(a: i64, b: i64) -> i64 { b + a }");
        assert!(are_algorithmically_equivalent(&add_ab, &add_ba));
    }

    #[test]
    fn bounded_egraph_terminates_on_adversarial_deep_expression() {
        // Build a deeply nested commutative chain that would blow up an unbounded e-graph.
        let mut expr = AlgoExpr::Param(0);
        for i in 1..40 {
            expr = AlgoExpr::Binary(
                AlgoBinOp::And,
                Box::new(expr),
                Box::new(AlgoExpr::Binary(
                    AlgoBinOp::Eq,
                    Box::new(AlgoExpr::Param(0)),
                    Box::new(AlgoExpr::Lit(AlgoLit::Int(i))),
                )),
            );
        }
        let mut eg = AlgoEGraph::new();
        let root = eg.add_expr(&expr).expect("fits within initial node cap");
        eg.saturate();
        assert!(eg.node_count <= MAX_ENODES);
        assert!(eg.extract_canonical(root).is_some());
    }

    #[test]
    fn wave21_path_split_ascii_byte_set_and_guarded_slices() {
        let split_a = parse_fn(
            r#"
            fn valid_path_a(s: &str) -> bool {
                s.split('/').all(|p| !p.is_empty() && p != "." && p != "..")
            }
            "#,
        );
        let split_b = parse_fn(
            r#"
            fn valid_path_b(s: &str) -> bool {
                for p in s.split('/') {
                    if p.is_empty() || p == "." || p == ".." {
                        return false;
                    }
                }
                true
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(&split_a, &split_b));

        let ident_a = parse_fn(
            r#"
            fn is_nix_ident_a(s: &str) -> bool {
                let bytes = s.as_bytes();
                if bytes.is_empty() {
                    return false;
                }
                bytes.first().copied().is_some_and(|b| b.is_ascii_lowercase())
                    && bytes[1..].iter().all(|&b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"_/.-[]$".contains(&b))
            }
            "#,
        );
        let ident_b = parse_fn(
            r#"
            fn is_nix_ident_b(v: &str) -> bool {
                let bs = v.as_bytes();
                bs.len() >= 1
                    && bs.get(0).copied().is_some_and(|c| (b'a'..=b'z').contains(&c))
                    && bs[1..].iter().copied().all(|c| (b'a'..=b'z').contains(&c) || (b'0'..=b'9').contains(&c) || b"$[]-./_".contains(&c))
            }
            "#,
        );
        let ca = lower_item_fn(&ident_a).and_then(|e| canonicalize_algo_expr(&e));
        let cb = lower_item_fn(&ident_b).and_then(|e| canonicalize_algo_expr(&e));
        assert_eq!(ca, cb, "ident_a={ca:?}\nident_b={cb:?}");

        // Unguarded slice indexing must fail closed (cannot lower).
        let unguarded_tail = parse_fn(
            r#"
            fn bad_tail(bytes: &[u8]) -> bool {
                bytes[1..].iter().all(|&b| b.is_ascii_alphanumeric())
            }
            "#,
        );
        assert!(lower_item_fn(&unguarded_tail).is_none());

        let unguarded_zero = parse_fn(
            r#"
            fn bad_zero(bytes: &[u8]) -> bool {
                bytes[0].is_ascii_alphabetic()
            }
            "#,
        );
        assert!(lower_item_fn(&unguarded_zero).is_none());
    }

    #[test]
    fn wave21_overflow_try_from_map_or_and_checked_arith() {
        let map_or = parse_fn(
            r#"
            fn exceeds_a(count: usize, limit: u32) -> bool {
                u32::try_from(count).map_or(true, |v| v > limit)
            }
            "#,
        );
        let match_ok = parse_fn(
            r#"
            fn exceeds_b(n: usize, max: u32) -> bool {
                match u32::try_from(n) {
                    Ok(v) => v > max,
                    Err(_) => true,
                }
            }
            "#,
        );
        let ok_map_or = parse_fn(
            r#"
            fn exceeds_c(n: usize, max: u32) -> bool {
                u32::try_from(n).ok().map_or(true, |v| max < v)
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(&map_or, &match_ok));
        assert!(are_algorithmically_equivalent(&map_or, &ok_map_or));

        // Commutativity of checked_add / saturating_add vs non-commutativity of sub.
        let cadd_ab = parse_fn("fn f(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }");
        let cadd_ba = parse_fn("fn g(a: u64, b: u64) -> Option<u64> { b.checked_add(a) }");
        assert!(are_algorithmically_equivalent(&cadd_ab, &cadd_ba));

        let csub_ab = parse_fn("fn f(a: u64, b: u64) -> Option<u64> { a.checked_sub(b) }");
        let csub_ba = parse_fn("fn g(a: u64, b: u64) -> Option<u64> { b.checked_sub(a) }");
        assert!(!are_algorithmically_equivalent(&csub_ab, &csub_ba));

        let sadd_ab = parse_fn("fn f(a: u32, b: u32) -> u32 { a.saturating_add(b) }");
        let sadd_ba = parse_fn("fn g(a: u32, b: u32) -> u32 { b.saturating_add(a) }");
        assert!(are_algorithmically_equivalent(&sadd_ab, &sadd_ba));

        let ssub_ab = parse_fn("fn f(a: u32, b: u32) -> u32 { a.saturating_sub(b) }");
        let ssub_ba = parse_fn("fn g(a: u32, b: u32) -> u32 { b.saturating_sub(a) }");
        assert!(!are_algorithmically_equivalent(&ssub_ab, &ssub_ba));
    }

    #[test]
    fn wave22_impl_methods_newtypes_struct_ctors_and_helper_inlining() {
        // 1. Struct constructors with reordered field order unify canonically.
        let ctor_a = parse_fn(
            r#"
            fn mk_a(size: u64, ok: bool) -> Summary {
                Summary { size: size, ok: ok }
            }
            "#,
        );
        let ctor_b = parse_fn(
            r#"
            fn mk_b(n: u64, flag: bool) -> Summary {
                Summary { ok: flag, size: n }
            }
            "#,
        );
        assert!(are_algorithmically_equivalent(&ctor_a, &ctor_b));

        // 2. Inherent `&self` methods (including `self.helper()` and `Self::helper()` inlining)
        //    match equivalent free functions with qualified symbol names.
        let sources = vec![
            (
                "repo-a".to_owned(),
                "src/a.rs".to_owned(),
                r#"
                pub struct Digest<'a>(&'a str);
                impl Digest<'_> {
                    fn is_lower_hex(b: u8) -> bool {
                        b.is_ascii_hexdigit() && !b.is_ascii_uppercase()
                    }
                    fn has_len(&self) -> bool {
                        self.0.len() == 64
                    }
                    pub fn is_valid(&self) -> bool {
                        self.has_len() && self.0.bytes().all(|b| Self::is_lower_hex(b))
                    }
                }
                "#
                .to_owned(),
            ),
            (
                "repo-b".to_owned(),
                "src/b.rs".to_owned(),
                r#"
                pub struct Digest<'a>(&'a str);
                pub fn check_digest(d: &Digest<'_>) -> bool {
                    if d.0.len() != 64 {
                        return false;
                    }
                    for b in d.0.bytes() {
                        if !matches!(b, b'0'..=b'9' | b'a'..=b'f') {
                            return false;
                        }
                    }
                    true
                }
                "#
                .to_owned(),
            ),
        ];
        let matches = find_algorithmic_equivalences(&sources, 3);
        let pair = matches
            .iter()
            .find(|m| m.left_symbol == "Digest::is_valid" && m.right_symbol == "check_digest")
            .expect("expected Digest::is_valid == check_digest");
        assert!(!pair.syntactic_match);
        assert!(
            pair.lean_proof.is_some(),
            "expected Lean proof for Digest::is_valid == check_digest"
        );
    }

    #[test]
    fn indexed_algo_entry_is_send_sync_and_order_independent() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<IndexedAlgoEntry>();

        let sources = vec![
            (
                "repo-a".to_owned(),
                "src/a.rs".to_owned(),
                "pub fn is_hex_a(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }".to_owned(),
            ),
            (
                "repo-b".to_owned(),
                "src/b.rs".to_owned(),
                "pub fn is_hex_b(s: &str) -> bool { if s.len() != 64 { return false; } for b in s.bytes() { if !matches!(b, b'0'..=b'9' | b'a'..=b'f') { return false; } } true }".to_owned(),
            ),
        ];

        let seq = find_algorithmic_equivalences(&sources, 3);
        let mut rev_entries = Vec::new();
        for (repo, path, src) in sources.iter().rev() {
            rev_entries.extend(index_algo_functions_in_file(repo, path, src, 3));
        }
        let from_groups =
            find_algorithmic_equivalences_from_groups(group_indexed_algo_functions(rev_entries));
        assert_eq!(seq.len(), 1);
        assert_eq!(seq, from_groups);
    }

    #[test]
    fn wave27_const_folding_as_bytes_iter_fn_paths_and_ascii_chars_lowering() {
        // 1. Constant-folded BLAKE3_HEX_LENGTH + `.chars().all(...)` produces the EXACT SAME
        //    `algo_hash` as `.as_bytes().iter().all(|b| matches!(...))`, `|&b|`, `|b: &u8|`,
        //    and `.as_bytes().iter().copied().all(...)` — AND synthesizes Lean 4 proofs!
        let sources = vec![
            (
                "repo-a".to_owned(),
                "src/a.rs".to_owned(),
                r#"
                const BLAKE3_HEX_LENGTH: usize = blake3::OUT_LEN * 2;
                pub fn is_hex_chars(s: &str) -> bool {
                    s.len() == BLAKE3_HEX_LENGTH
                        && s.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
                }
                "#
                .to_owned(),
            ),
            (
                "repo-b".to_owned(),
                "src/b.rs".to_owned(),
                r#"
                pub fn is_hex_as_bytes_matches(s: &str) -> bool {
                    s.len() == 64 && s.as_bytes().iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                }
                "#
                .to_owned(),
            ),
            (
                "repo-c".to_owned(),
                "src/c.rs".to_owned(),
                r#"
                pub fn is_hex_ref_pat(s: &str) -> bool {
                    s.len() == 64 && s.as_bytes().iter().all(|&b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
                }
                "#
                .to_owned(),
            ),
            (
                "repo-d".to_owned(),
                "src/d.rs".to_owned(),
                r#"
                pub fn is_hex_typed_ref(s: &str) -> bool {
                    s.len() == 64 && s.as_bytes().iter().all(|b: &u8| (*b).is_ascii_hexdigit() && !(*b).is_ascii_uppercase())
                }
                "#
                .to_owned(),
            ),
            (
                "repo-e".to_owned(),
                "src/e.rs".to_owned(),
                r#"
                pub fn is_hex_copied(s: &str) -> bool {
                    s.len() == 64 && s.as_bytes().iter().copied().all(|b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                }
                "#
                .to_owned(),
            ),
        ];

        let groups = index_algo_functions(&sources, 3);
        let group_summary: Vec<(String, String)> = groups
            .values()
            .flatten()
            .map(|f| (f.symbol.clone(), f.canonical_ir.clone()))
            .collect();
        assert_eq!(
            groups.len(),
            1,
            "all 5 lowercase-hex variants must unify under one algo_hash; got {group_summary:#?}"
        );
        let group = groups.values().next().expect("single group");
        assert_eq!(group.len(), 5);
        assert!(
            group[0].canonical_ir.contains("(bytes $P0)"),
            "expected Bytes lowering, got: {}",
            group[0].canonical_ir
        );
        let matches = find_algorithmic_equivalences(&sources, 3);
        assert!(!matches.is_empty());
        for m in &matches {
            assert!(
                m.lean_proof.is_some(),
                "expected Lean 4 proof for {} == {}",
                m.left_symbol,
                m.right_symbol
            );
        }

        // 2. Bare function-path predicates (`u8::is_ascii_hexdigit`, `char::is_ascii_hexdigit`)
        //    match `s.bytes().all(|b| b.is_ascii_hexdigit())`.
        let fn_path_sources = vec![
            (
                "r1".to_owned(),
                "a.rs".to_owned(),
                "pub fn f1(s: &str) -> bool { s.len() == 64 && s.as_bytes().iter().all(u8::is_ascii_hexdigit) }"
                    .to_owned(),
            ),
            (
                "r2".to_owned(),
                "b.rs".to_owned(),
                "pub fn f2(s: &str) -> bool { s.len() == 64 && s.chars().all(char::is_ascii_hexdigit) }"
                    .to_owned(),
            ),
            (
                "r3".to_owned(),
                "c.rs".to_owned(),
                "pub fn f3(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()) }"
                    .to_owned(),
            ),
        ];
        let fn_path_groups = index_algo_functions(&fn_path_sources, 3);
        let fn_path_summary: Vec<(String, String)> = fn_path_groups
            .values()
            .flatten()
            .map(|f| (f.symbol.clone(), f.canonical_ir.clone()))
            .collect();
        assert_eq!(
            fn_path_groups.len(),
            1,
            "u8::is_ascii_hexdigit, char::is_ascii_hexdigit, and closure must share algo_hash; got {fn_path_summary:#?}"
        );
        let fn_path_matches = find_algorithmic_equivalences(&fn_path_sources, 3);
        assert!(!fn_path_matches.is_empty());
        for m in &fn_path_matches {
            assert!(
                m.lean_proof.is_some(),
                "expected Lean 4 proof for {} == {}",
                m.left_symbol,
                m.right_symbol
            );
        }

        // 3. Negated ASCII predicates & new ASCII classes (`is_ascii_control`, `is_ascii_whitespace`,
        //    `is_ascii_graphic`, `is_ascii_punctuation`) lower soundly from `.chars()` to `Bytes`.
        let ctrl_chars = parse_fn(
            "fn f(s: &str) -> bool { s.chars().all(|c| !c.is_ascii_control() && c != '/') }",
        );
        let ctrl_bytes = parse_fn(
            "fn g(s: &str) -> bool { s.bytes().all(|b| !b.is_ascii_control() && b != b'/') }",
        );
        assert!(are_algorithmically_equivalent(&ctrl_chars, &ctrl_bytes));
        assert!(
            synthesize_lean_equiv_theorem_with_context(
                &ctrl_chars,
                &ctrl_bytes,
                &LeanSynthesisContext::default(),
                &LeanSynthesisContext::default(),
            )
            .is_some()
        );

        for method in [
            "is_ascii_control",
            "is_ascii_whitespace",
            "is_ascii_graphic",
            "is_ascii_punctuation",
        ] {
            let a = parse_fn(&format!(
                "fn f(s: &str) -> bool {{ s.chars().any(char::{method}) }}"
            ));
            let b = parse_fn(&format!(
                "fn g(s: &str) -> bool {{ s.as_bytes().iter().any(u8::{method}) }}"
            ));
            assert!(
                are_algorithmically_equivalent(&a, &b),
                "expected chars().any(char::{method}) == as_bytes().iter().any(u8::{method})"
            );
            assert!(
                synthesize_lean_equiv_theorem_with_context(
                    &a,
                    &b,
                    &LeanSynthesisContext::default(),
                    &LeanSynthesisContext::default(),
                )
                .is_some(),
                "expected Lean 4 proof for {method}"
            );
        }

        // 4. Unicode predicates and non-ASCII char literals STILL fail closed (NOT lowered to Bytes).
        let unicode_alpha =
            parse_fn("fn f(s: &str) -> bool { s.chars().all(|c| c.is_alphabetic()) }");
        assert!(lower_item_fn(&unicode_alpha).is_none());
        assert!(
            synthesize_lean_equiv_theorem_with_context(
                &unicode_alpha,
                &unicode_alpha,
                &LeanSynthesisContext::default(),
                &LeanSynthesisContext::default(),
            )
            .is_none()
        );

        let unicode_ws = parse_fn("fn f(s: &str) -> bool { s.chars().all(|c| c.is_whitespace()) }");
        assert!(lower_item_fn(&unicode_ws).is_none());

        let unicode_num = parse_fn("fn f(s: &str) -> bool { s.chars().all(|c| c.is_numeric()) }");
        assert!(lower_item_fn(&unicode_num).is_none());

        let non_ascii_lit = parse_fn("fn f(s: &str) -> bool { s.chars().all(|c| c != 'é') }");
        let lowered_non_ascii = lower_item_fn(&non_ascii_lit).expect("lowers as Chars");
        let mut eg = AlgoEGraph::new();
        let root = eg.add_expr(&lowered_non_ascii).expect("add");
        eg.saturate();
        let (ir, _) = eg.extract_canonical(root).expect("extract");
        assert!(
            ir.contains("(chars $P0)") && !ir.contains("(bytes $P0)"),
            "non-ASCII char literal must NOT lower to bytes: {ir}"
        );
        assert!(
            synthesize_lean_equiv_theorem_with_context(
                &non_ascii_lit,
                &non_ascii_lit,
                &LeanSynthesisContext::default(),
                &LeanSynthesisContext::default(),
            )
            .is_none(),
            "non-ASCII char literal must fail closed in Lean 4 proof synthesis"
        );

        let char_cast = parse_fn("fn f(s: &str) -> bool { s.chars().all(|c| (c as u32) < 200) }");
        assert!(
            synthesize_lean_equiv_theorem_with_context(
                &char_cast,
                &char_cast,
                &LeanSynthesisContext::default(),
                &LeanSynthesisContext::default(),
            )
            .is_none(),
            "char cast `c as u32` must fail closed in Lean 4 proof synthesis"
        );
    }
}
