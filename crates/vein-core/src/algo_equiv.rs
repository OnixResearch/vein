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

use syn::visit::Visit;

use crate::extract::{
    LeanSynthesisContext, synthesize_differential_test, synthesize_lean_equiv_theorem_with_context,
    synthesize_vermilion_equiv_harness,
};
use crate::macro_ast::{ParsedMacroBody, parse_known_macro};
use crate::normalize::{
    PrimitiveConstMap, PrimitiveConstScope, canonicalize_fn_block, collect_primitive_consts,
    extract_syn_file,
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
    Bool(bool),
    Int(i128),
    Char(char),
    Byte(u8),
    Str(String),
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
    Len(Box<AlgoExpr>),
    IsAsciiLowerHex(Box<AlgoExpr>),
    IsAsciiHexDigit(Box<AlgoExpr>),
    IsAsciiDigit(Box<AlgoExpr>),
    IsAsciiUppercase(Box<AlgoExpr>),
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
            | Self::Len(a)
            | Self::IsAsciiLowerHex(a)
            | Self::IsAsciiHexDigit(a)
            | Self::IsAsciiDigit(a)
            | Self::IsAsciiUppercase(a) => 1 + a.node_count(),
            Self::Binary(_, a, b)
            | Self::OptionUnwrapOr { opt: a, default: b }
            | Self::StripPrefix(a, b) => 1 + a.node_count() + b.node_count(),
            Self::IterAll { iter, pred, .. }
            | Self::IterAny { iter, pred, .. }
            | Self::OptionIsSomeAnd {
                opt: iter, pred, ..
            } => 1 + iter.node_count() + pred.node_count(),
            Self::IterFold {
                iter, init, body, ..
            } => 1 + iter.node_count() + init.node_count() + body.node_count(),
            Self::If {
                cond,
                then_e,
                else_e,
            } => 1 + cond.node_count() + then_e.node_count() + else_e.node_count(),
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
            Self::Len(a) => Self::Len(Box::new(a.substitute_params_inner(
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
    /// Current binder nesting depth (for alpha- and commutation-invariant `$B<depth>`).
    binder_depth: usize,
    /// Node budget counter to prevent exponential expansion.
    nodes: usize,
    /// Optional table of pure same-file helper functions: name -> (param_count, body_ir).
    helpers: &'h BTreeMap<String, (usize, AlgoExpr)>,
    /// Remaining inline depth for helper calls.
    inline_depth: usize,
}

impl<'h> LowerEnv<'h> {
    fn new(helpers: &'h BTreeMap<String, (usize, AlgoExpr)>) -> Self {
        Self {
            scopes: vec![BTreeMap::new()],
            binder_depth: 0,
            nodes: 0,
            helpers,
            inline_depth: MAX_HELPER_INLINE_DEPTH,
        }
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
    lower_item_fn_with_context(item_fn, &empty_helpers, &empty_consts)
}

fn lower_item_fn_with_context(
    item_fn: &syn::ItemFn,
    helpers: &BTreeMap<String, (usize, AlgoExpr)>,
    consts: &PrimitiveConstMap,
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

    let mut env = LowerEnv::new(helpers);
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

    // 1. Local `let` binding (including mutable accumulator fold and `let Some(v) = opt else { ... }`).
    if let syn::Stmt::Local(local) = first {
        let init = local.init.as_ref()?;

        // `let Some(v) = opt else { return false; }; rest` -> `OptionIsSomeAnd`
        // `let Some(v) = opt else { return default; }; v` -> `OptionUnwrapOr`
        if let Some((_, diverge)) = &init.diverge {
            return lower_let_else(local, &init.expr, diverge, rest, env);
        }

        // Mutable accumulator fold:
        // `let mut acc = INIT; for item in iter { acc = OP(acc, item); } rest`
        if let Some(acc_name) = pat_is_mut_ident(&local.pat)
            && let Some(syn::Stmt::Expr(syn::Expr::ForLoop(for_loop), _)) = rest.first()
            && let Some(fold_expr) = try_lower_fold_loop(&acc_name, &init.expr, for_loop, env)
        {
            env.push_scope();
            env.bind(acc_name, fold_expr);
            let res = lower_stmts(&rest[1..], env);
            env.pop_scope();
            return res;
        }

        // Immutable pure `let x = init; rest`
        let name = simple_pat_ident(&local.pat)?;
        let init_expr = lower_expr(&init.expr, env)?;
        env.push_scope();
        env.bind(name, init_expr);
        let res = lower_stmts(rest, env);
        env.pop_scope();
        return res;
    }

    // 2. Early-return guard: `if cond { return ...; } rest`
    if let syn::Stmt::Expr(syn::Expr::If(expr_if), _) = first
        && expr_if.else_branch.is_none()
        && let Some(ret_expr) = extract_single_return_from_block(&expr_if.then_branch)
    {
        let cond = lower_expr(&expr_if.cond, env)?;
        let ret_val = lower_expr(ret_expr, env)?;
        let tail = lower_stmts(rest, env)?;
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
    let some_binder = extract_some_pat_ident(&local.pat)?;
    let diverge_ret = match diverge {
        syn::Expr::Block(eb) => extract_single_return_from_block(&eb.block)?,
        syn::Expr::Return(r) => r.expr.as_deref()?,
        _ => return None,
    };
    let opt_expr = lower_expr(scrutinee, env)?;
    let default_expr = lower_expr(diverge_ret, env)?;
    let binder_id = env.binder_depth;
    env.binder_depth += 1;
    env.push_scope();
    env.bind(some_binder, AlgoExpr::Bound(binder_id));
    let body_expr = lower_stmts(rest, env);
    env.pop_scope();
    env.binder_depth -= 1;
    let body_expr = body_expr?;
    env.charge(1)?;

    if default_expr == AlgoExpr::Lit(AlgoLit::Bool(false)) {
        return Some(AlgoExpr::OptionIsSomeAnd {
            opt: Box::new(opt_expr),
            binder: binder_id,
            pred: Box::new(body_expr),
        });
    }
    if body_expr == AlgoExpr::Bound(binder_id) {
        return Some(AlgoExpr::OptionUnwrapOr {
            opt: Box::new(opt_expr),
            default: Box::new(default_expr),
        });
    }
    None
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
    if for_loop.label.is_some() || for_loop.body.stmts.len() != 1 {
        return None;
    }
    let syn::Stmt::Expr(syn::Expr::If(inner_if), _) = &for_loop.body.stmts[0] else {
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

    let item_name = simple_pat_ident(&for_loop.pat)?;
    let iter_expr = lower_iter_expr(&for_loop.expr, env)?;

    let binder_id = env.binder_depth;
    env.binder_depth += 1;
    env.push_scope();
    env.bind(item_name, AlgoExpr::Bound(binder_id));
    let cond_expr = lower_expr(&inner_if.cond, env);
    env.pop_scope();
    env.binder_depth -= 1;
    let cond_expr = cond_expr?;

    let tail_expr = lower_stmts(rest, env)?;
    env.charge(2)?;

    if !ret_lit {
        // `for x in iter { if cond { return false; } } tail`
        let all_expr = AlgoExpr::IterAll {
            iter: Box::new(iter_expr),
            binder: binder_id,
            pred: Box::new(AlgoExpr::Unary(AlgoUnaryOp::Not, Box::new(cond_expr))),
        };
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
        let any_expr = AlgoExpr::IterAny {
            iter: Box::new(iter_expr),
            binder: binder_id,
            pred: Box::new(cond_expr),
        };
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
/// `.copied()`, `.cloned()`, and normalizing `.as_bytes()` to `Bytes`.
fn lower_iter_expr(expr: &syn::Expr, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let expr = strip_parens_and_refs(expr);
    if let syn::Expr::MethodCall(mc) = expr
        && mc.turbofish.is_none()
        && mc.args.is_empty()
    {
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
    lower_expr(expr, env)
}

fn lower_expr(expr: &syn::Expr, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let expr = strip_parens_and_refs(expr);
    env.charge(1)?;

    match expr {
        syn::Expr::Block(eb) if eb.label.is_none() => lower_stmts(&eb.block.stmts, env),
        syn::Expr::Lit(el) => lower_lit(&el.lit),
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
            let rhs = lower_expr(&b.right, env)?;
            Some(AlgoExpr::Binary(op, Box::new(lhs), Box::new(rhs)))
        }
        syn::Expr::If(ei) => lower_if_expr(ei, env),
        syn::Expr::Match(em) => lower_match_expr(em, env),
        syn::Expr::MethodCall(mc) => lower_method_call(mc, env),
        syn::Expr::Call(ec) => lower_call_expr(ec, env),
        syn::Expr::Macro(em) => lower_macro_expr(em, env),
        _ => None,
    }
}

fn lower_lit(lit: &syn::Lit) -> Option<AlgoExpr> {
    match lit {
        syn::Lit::Bool(b) => Some(AlgoExpr::Lit(AlgoLit::Bool(b.value))),
        syn::Lit::Int(i) => Some(AlgoExpr::Lit(AlgoLit::Int(i.base10_parse::<i128>().ok()?))),
        syn::Lit::Char(c) => Some(AlgoExpr::Lit(AlgoLit::Char(c.value()))),
        syn::Lit::Byte(b) => Some(AlgoExpr::Lit(AlgoLit::Byte(b.value()))),
        syn::Lit::Str(s) => Some(AlgoExpr::Lit(AlgoLit::Str(s.value()))),
        _ => None,
    }
}

fn lower_if_expr(ei: &syn::ExprIf, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    let (_, else_syn) = ei.else_branch.as_ref()?;

    // `if let Some(v) = opt { body } else { default }`
    if let syn::Expr::Let(el) = strip_parens_and_refs(&ei.cond) {
        let some_binder = extract_some_pat_ident(&el.pat)?;
        let opt_expr = lower_expr(&el.expr, env)?;
        let else_expr = lower_expr(else_syn, env)?;
        let binder_id = env.binder_depth;
        env.binder_depth += 1;
        env.push_scope();
        env.bind(some_binder, AlgoExpr::Bound(binder_id));
        let then_expr = lower_stmts(&ei.then_branch.stmts, env);
        env.pop_scope();
        env.binder_depth -= 1;
        let then_expr = then_expr?;

        if else_expr == AlgoExpr::Lit(AlgoLit::Bool(false)) {
            return Some(AlgoExpr::OptionIsSomeAnd {
                opt: Box::new(opt_expr),
                binder: binder_id,
                pred: Box::new(then_expr),
            });
        }
        if then_expr == AlgoExpr::Bound(binder_id) {
            return Some(AlgoExpr::OptionUnwrapOr {
                opt: Box::new(opt_expr),
                default: Box::new(else_expr),
            });
        }
        return None;
    }

    let cond = lower_expr(&ei.cond, env)?;
    let then_e = lower_stmts(&ei.then_branch.stmts, env)?;
    let else_e = lower_expr(else_syn, env)?;
    Some(AlgoExpr::If {
        cond: Box::new(cond),
        then_e: Box::new(then_e),
        else_e: Box::new(else_e),
    })
}

fn extract_some_pat_ident(pat: &syn::Pat) -> Option<String> {
    let syn::Pat::TupleStruct(pts) = pat else {
        return None;
    };
    let last = pts.path.segments.last()?;
    if last.ident != "Some" || pts.elems.len() != 1 {
        return None;
    }
    simple_pat_ident(&pts.elems[0])
}

fn is_none_or_wild_pat(pat: &syn::Pat) -> bool {
    match pat {
        syn::Pat::Wild(_) => true,
        syn::Pat::Ident(pi) if pi.subpat.is_none() && pi.ident == "None" => true,
        syn::Pat::Path(pp) => pp
            .path
            .segments
            .last()
            .is_some_and(|seg| seg.ident == "None"),
        _ => false,
    }
}

fn lower_match_expr(em: &syn::ExprMatch, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    if em.arms.len() != 2 || em.arms.iter().any(|a| a.guard.is_some()) {
        return None;
    }
    let (some_arm, none_arm) = if extract_some_pat_ident(&em.arms[0].pat).is_some()
        && is_none_or_wild_pat(&em.arms[1].pat)
    {
        (&em.arms[0], &em.arms[1])
    } else if extract_some_pat_ident(&em.arms[1].pat).is_some()
        && is_none_or_wild_pat(&em.arms[0].pat)
    {
        (&em.arms[1], &em.arms[0])
    } else {
        return None;
    };

    let some_binder = extract_some_pat_ident(&some_arm.pat)?;
    let opt_expr = lower_expr(&em.expr, env)?;
    let none_expr = lower_expr(&none_arm.body, env)?;

    let binder_id = env.binder_depth;
    env.binder_depth += 1;
    env.push_scope();
    env.bind(some_binder, AlgoExpr::Bound(binder_id));
    let some_expr = lower_expr(&some_arm.body, env);
    env.pop_scope();
    env.binder_depth -= 1;
    let some_expr = some_expr?;

    if none_expr == AlgoExpr::Lit(AlgoLit::Bool(false)) {
        return Some(AlgoExpr::OptionIsSomeAnd {
            opt: Box::new(opt_expr),
            binder: binder_id,
            pred: Box::new(some_expr),
        });
    }
    if some_expr == AlgoExpr::Bound(binder_id) {
        return Some(AlgoExpr::OptionUnwrapOr {
            opt: Box::new(opt_expr),
            default: Box::new(none_expr),
        });
    }
    None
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
    env.binder_depth += 1;
    env.push_scope();
    env.bind(param_name, AlgoExpr::Bound(binder_id));
    let body = lower_expr(&cl.body, env);
    env.pop_scope();
    env.binder_depth -= 1;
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
    env.binder_depth += 2;
    env.push_scope();
    env.bind(p0, AlgoExpr::Bound(b0));
    env.bind(p1, AlgoExpr::Bound(b1));
    let body = lower_expr(&cl.body, env);
    env.pop_scope();
    env.binder_depth -= 2;
    Some((b0, b1, body?))
}

fn lower_method_call(mc: &syn::ExprMethodCall, env: &mut LowerEnv<'_>) -> Option<AlgoExpr> {
    if mc.turbofish.is_some() {
        return None;
    }
    let method = mc.method.to_string();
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
        ("is_ascii_hexdigit", 0) => Some(AlgoExpr::IsAsciiHexDigit(Box::new(lower_expr(
            &mc.receiver,
            env,
        )?))),
        ("is_ascii_digit", 0) => Some(AlgoExpr::IsAsciiDigit(Box::new(lower_expr(
            &mc.receiver,
            env,
        )?))),
        ("is_ascii_uppercase", 0) => Some(AlgoExpr::IsAsciiUppercase(Box::new(lower_expr(
            &mc.receiver,
            env,
        )?))),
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
        ("all", 1) => {
            let iter = lower_iter_expr(&mc.receiver, env)?;
            let (binder, pred) = lower_unary_closure(&mc.args[0], env)?;
            Some(AlgoExpr::IterAll {
                iter: Box::new(iter),
                binder,
                pred: Box::new(pred),
            })
        }
        ("any", 1) => {
            let iter = lower_iter_expr(&mc.receiver, env)?;
            let (binder, pred) = lower_unary_closure(&mc.args[0], env)?;
            Some(AlgoExpr::IterAny {
                iter: Box::new(iter),
                binder,
                pred: Box::new(pred),
            })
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
        ("is_some_and", 1) => {
            let opt = lower_expr(&mc.receiver, env)?;
            let (binder, pred) = lower_unary_closure(&mc.args[0], env)?;
            Some(AlgoExpr::OptionIsSomeAnd {
                opt: Box::new(opt),
                binder,
                pred: Box::new(pred),
            })
        }
        ("unwrap_or", 1) => Some(AlgoExpr::OptionUnwrapOr {
            opt: Box::new(lower_expr(&mc.receiver, env)?),
            default: Box::new(lower_expr(&mc.args[0], env)?),
        }),
        _ => None,
    }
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
        syn::Pat::Paren(pp) => lower_pat_predicate(subj, &pp.pat, env),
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
    Len(EClassId),
    IsAsciiLowerHex(EClassId),
    IsAsciiHexDigit(EClassId),
    IsAsciiDigit(EClassId),
    IsAsciiUppercase(EClassId),
    OptionIsSomeAnd(EClassId, usize, EClassId),
    OptionUnwrapOr(EClassId, EClassId),
    StripPrefix(EClassId, EClassId),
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
            ENode::Len(a) => ENode::Len(self.find(a)),
            ENode::IsAsciiLowerHex(a) => ENode::IsAsciiLowerHex(self.find(a)),
            ENode::IsAsciiHexDigit(a) => ENode::IsAsciiHexDigit(self.find(a)),
            ENode::IsAsciiDigit(a) => ENode::IsAsciiDigit(self.find(a)),
            ENode::IsAsciiUppercase(a) => ENode::IsAsciiUppercase(self.find(a)),
            ENode::OptionIsSomeAnd(o, b, p) => {
                ENode::OptionIsSomeAnd(self.find(o), b, self.find(p))
            }
            ENode::OptionUnwrapOr(o, d) => ENode::OptionUnwrapOr(self.find(o), self.find(d)),
            ENode::StripPrefix(a, b) => ENode::StripPrefix(self.find(a), self.find(b)),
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
            AlgoExpr::Len(a) => ENode::Len(self.add_expr(a)?),
            AlgoExpr::IsAsciiLowerHex(a) => ENode::IsAsciiLowerHex(self.add_expr(a)?),
            AlgoExpr::IsAsciiHexDigit(a) => ENode::IsAsciiHexDigit(self.add_expr(a)?),
            AlgoExpr::IsAsciiDigit(a) => ENode::IsAsciiDigit(self.add_expr(a)?),
            AlgoExpr::IsAsciiUppercase(a) => ENode::IsAsciiUppercase(self.add_expr(a)?),
            AlgoExpr::OptionIsSomeAnd { opt, binder, pred } => {
                ENode::OptionIsSomeAnd(self.add_expr(opt)?, *binder, self.add_expr(pred)?)
            }
            AlgoExpr::OptionUnwrapOr { opt, default } => {
                ENode::OptionUnwrapOr(self.add_expr(opt)?, self.add_expr(default)?)
            }
            AlgoExpr::StripPrefix(a, b) => ENode::StripPrefix(self.add_expr(a)?, self.add_expr(b)?),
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
                            self.collect_demorgan_reverse(cid, a, b, AlgoBinOp::Or, &mut actions);
                            self.collect_lower_hex_and(cid, a, b, &mut actions);
                        }
                        if op == AlgoBinOp::Or {
                            if self.class_has_bool(b, false) {
                                actions.push(RewriteAction::UnionClasses(cid, a));
                            }
                            if self.class_has_bool(a, false) {
                                actions.push(RewriteAction::UnionClasses(cid, b));
                            }
                            self.collect_demorgan_reverse(cid, a, b, AlgoBinOp::And, &mut actions);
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
                                    // Iterator duality:
                                    // Not(IterAny(it, v, Not(p))) == IterAll(it, v, p)
                                    // Not(IterAll(it, v, Not(p))) == IterAny(it, v, p)
                                    ENode::IterAny(it, v, pred_class) => {
                                        let rp = self.find_const(pred_class);
                                        if let Some(p_nodes) = self.classes.get(&rp) {
                                            for pn in p_nodes {
                                                if let ENode::Unary(AlgoUnaryOp::Not, p) = *pn {
                                                    actions.push(RewriteAction::AddAndUnion(
                                                        cid,
                                                        ENode::IterAll(it, v, p),
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                    ENode::IterAll(it, v, pred_class) => {
                                        let rp = self.find_const(pred_class);
                                        if let Some(p_nodes) = self.classes.get(&rp) {
                                            for pn in p_nodes {
                                                if let ENode::Unary(AlgoUnaryOp::Not, p) = *pn {
                                                    actions.push(RewriteAction::AddAndUnion(
                                                        cid,
                                                        ENode::IterAny(it, v, p),
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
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
        ENode::Len(a) => {
            let (ca, sa) = get(*a)?;
            Some((1 + ca, format!("(len {sa})")))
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
        AlgoLit::Bool(b) => format!("bool({b})"),
        AlgoLit::Int(i) => format!("int({i})"),
        AlgoLit::Char(c) => format!("char({c:?})"),
        AlgoLit::Byte(b) => format!("byte({b})"),
        AlgoLit::Str(s) => format!("str({s:?})"),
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

pub(crate) struct IndexedAlgoFn {
    pub(crate) repo: String,
    pub(crate) path: String,
    pub(crate) symbol: String,
    pub(crate) line: usize,
    pub(crate) canonical_ir: String,
    pub(crate) algo_hash: String,
    pub(crate) exact_hash: Option<String>,
    pub(crate) item_fn: syn::ItemFn,
    pub(crate) lean_ctx: LeanSynthesisContext,
}

/// Index all pure non-test Rust functions across `sources` that lower to [`AlgoExpr`] with
/// at least `min_nodes` nodes, returning them grouped deterministically by `(param_count, algo_hash)`.
pub(crate) fn index_algo_functions(
    sources: &[(String, String, String)],
    min_nodes: usize,
) -> BTreeMap<(usize, String), Vec<IndexedAlgoFn>> {
    let mut groups: BTreeMap<(usize, String), Vec<IndexedAlgoFn>> = BTreeMap::new();

    for (repo, path, source) in sources {
        let Ok(file) = syn::parse_file(source) else {
            continue;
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
        collect_non_test_fns_with_consts(&file.items, &empty_consts, &mut fns);

        let mut helpers: BTreeMap<String, (usize, AlgoExpr)> = BTreeMap::new();
        let mut helper_asts: BTreeMap<String, &syn::ItemFn> = BTreeMap::new();
        let empty_helpers = BTreeMap::new();
        for (f, consts) in &fns {
            if let Some(ir) = lower_item_fn_with_context(f, &empty_helpers, consts)
                && ir.node_count() <= 32
            {
                let name = f.sig.ident.to_string();
                helpers.insert(name.clone(), (f.sig.inputs.len(), ir));
                helper_asts.insert(name, *f);
            }
        }

        for (f, consts) in fns {
            let Some(ir) = lower_item_fn_with_context(f, &helpers, &consts) else {
                continue;
            };
            if ir.node_count() < min_nodes {
                continue;
            }
            let Some((canonical_ir, algo_hash)) = canonicalize_algo_expr(&ir) else {
                continue;
            };
            let symbol = f.sig.ident.to_string();
            let line = f.sig.ident.span().start().line;
            let exact_hash = exact_hashes.get(&(symbol.clone(), line)).cloned();
            let param_count = f.sig.inputs.len();
            let picked_helpers = collect_referenced_helpers(f, &helper_asts);
            let lean_ctx = LeanSynthesisContext::new(consts, picked_helpers);

            groups
                .entry((param_count, algo_hash.clone()))
                .or_default()
                .push(IndexedAlgoFn {
                    repo: repo.clone(),
                    path: path.clone(),
                    symbol,
                    line,
                    canonical_ir,
                    algo_hash,
                    exact_hash,
                    item_fn: f.clone(),
                    lean_ctx,
                });
        }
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

fn collect_non_test_fns_with_consts<'a>(
    items: &'a [syn::Item],
    outer_consts: &PrimitiveConstMap,
    out: &mut Vec<(&'a syn::ItemFn, PrimitiveConstMap)>,
) {
    let mut local_consts = outer_consts.clone();
    for (k, v) in collect_primitive_consts(items) {
        local_consts.insert(k, v);
    }
    for item in items {
        match item {
            syn::Item::Fn(f) => {
                if !f.attrs.iter().any(is_test_attr) {
                    out.push((f, local_consts.clone()));
                }
            }
            syn::Item::Mod(m) => {
                if m.attrs.iter().any(is_test_attr) {
                    continue;
                }
                if let Some((_, inner)) = &m.content {
                    collect_non_test_fns_with_consts(inner, &local_consts, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_called_idents(block: &syn::Block) -> BTreeSet<String> {
    struct CalleeCollector(BTreeSet<String>);
    impl<'ast> Visit<'ast> for CalleeCollector {
        fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
            if let syn::Expr::Path(ep) = strip_parens_and_refs(&node.func)
                && ep.qself.is_none()
                && let Some(ident) = ep.path.get_ident()
            {
                self.0.insert(ident.to_string());
            }
            syn::visit::visit_expr_call(self, node);
        }
    }
    let mut v = CalleeCollector(BTreeSet::new());
    v.visit_block(block);
    v.0
}

fn collect_referenced_helpers(
    root_fn: &syn::ItemFn,
    all_helpers: &BTreeMap<String, &syn::ItemFn>,
) -> BTreeMap<String, syn::ItemFn> {
    let mut picked: BTreeMap<String, syn::ItemFn> = BTreeMap::new();
    let mut frontier = collect_called_idents(&root_fn.block);
    let root_name = root_fn.sig.ident.to_string();
    for _ in 0..MAX_HELPER_INLINE_DEPTH {
        let mut next = BTreeSet::new();
        for name in frontier {
            if name == root_name || picked.contains_key(&name) {
                continue;
            }
            if let Some(&helper_fn) = all_helpers.get(&name) {
                next.extend(collect_called_idents(&helper_fn.block));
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
}
