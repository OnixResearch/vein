//! Pure, zero-I/O Verus + Vermilion equivalence proof harness synthesizer.
//!
//! Given two pure sequential Rust functions (`left` and `right`) in Vermilion's supported
//! scalar fragment (`bool`, fixed-width integers `u8`..`u64`, `i8`..`i64`, `usize`/`isize`,
//! pure expressions without I/O, mutability, references, loops, or macros), synthesizes a
//! self-contained Verus module (`verus! { ... }`) whose `proof fn vein_equiv_proof(...)`
//! proves universal semantic equivalence (`__vein_left(args) == __vein_right(args)`) via
//! Vermilion's Lean 4 kernel (`vrml run`).
//!
//! Strictly fail-closed: returns `None` for any construct outside the pure Vermilion
//! spec-expression fragment.

use quote::ToTokens;

/// Scalar types supported natively by Vermilion's Lean 4 backend without extra imports.
const VERMILION_SCALAR_TYPES: &[&str] = &[
    "bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "usize", "isize",
];

fn scalar_type_name(ty: &syn::Type) -> Option<&'static str> {
    let syn::Type::Path(tp) = ty else {
        return None;
    };
    if tp.qself.is_some() {
        return None;
    }
    let ident = tp.path.get_ident()?.to_string();
    VERMILION_SCALAR_TYPES.iter().copied().find(|&s| s == ident)
}

fn simple_ident_pat(pat: &syn::Pat) -> Option<String> {
    match pat {
        syn::Pat::Ident(pi)
            if pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none() =>
        {
            Some(pi.ident.to_string())
        }
        _ => None,
    }
}

/// Verify that `block` contains only pure Verus `spec fn` expression constructs (pure
/// immutable `let` bindings plus a tail expression built from literals, local vars,
/// binary/unary ops, `if`, `match`, casts, and parenthesized expressions).
fn is_pure_vermilion_spec_block(block: &syn::Block) -> bool {
    if block.stmts.is_empty() {
        return false;
    }
    let last_idx = block.stmts.len() - 1;
    for (idx, stmt) in block.stmts.iter().enumerate() {
        if idx < last_idx {
            let syn::Stmt::Local(local) = stmt else {
                return false;
            };
            if simple_ident_pat(&local.pat).is_none() {
                return false;
            }
            let Some(init) = &local.init else {
                return false;
            };
            if init.diverge.is_some() || !is_pure_vermilion_spec_expr(&init.expr) {
                return false;
            }
        } else {
            let syn::Stmt::Expr(expr, None) = stmt else {
                return false;
            };
            if !is_pure_vermilion_spec_expr(expr) {
                return false;
            }
        }
    }
    true
}

fn is_pure_vermilion_spec_expr(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(l) => matches!(l.lit, syn::Lit::Bool(_) | syn::Lit::Int(_)),
        syn::Expr::Path(p) => p.qself.is_none() && p.path.get_ident().is_some(),
        syn::Expr::Paren(p) => is_pure_vermilion_spec_expr(&p.expr),
        syn::Expr::Group(g) => is_pure_vermilion_spec_expr(&g.expr),
        syn::Expr::Unary(u) => {
            matches!(u.op, syn::UnOp::Not(_) | syn::UnOp::Neg(_))
                && is_pure_vermilion_spec_expr(&u.expr)
        }
        syn::Expr::Binary(b) => {
            matches!(
                b.op,
                syn::BinOp::Add(_)
                    | syn::BinOp::Sub(_)
                    | syn::BinOp::Mul(_)
                    | syn::BinOp::Div(_)
                    | syn::BinOp::Rem(_)
                    | syn::BinOp::And(_)
                    | syn::BinOp::Or(_)
                    | syn::BinOp::BitXor(_)
                    | syn::BinOp::BitAnd(_)
                    | syn::BinOp::BitOr(_)
                    | syn::BinOp::Shl(_)
                    | syn::BinOp::Shr(_)
                    | syn::BinOp::Eq(_)
                    | syn::BinOp::Lt(_)
                    | syn::BinOp::Le(_)
                    | syn::BinOp::Ne(_)
                    | syn::BinOp::Ge(_)
                    | syn::BinOp::Gt(_)
            ) && is_pure_vermilion_spec_expr(&b.left)
                && is_pure_vermilion_spec_expr(&b.right)
        }
        syn::Expr::Cast(c) => {
            scalar_type_name(&c.ty).is_some() && is_pure_vermilion_spec_expr(&c.expr)
        }
        syn::Expr::If(if_expr) => {
            let Some((_, else_branch)) = &if_expr.else_branch else {
                return false;
            };
            is_pure_vermilion_spec_expr(&if_expr.cond)
                && is_pure_vermilion_spec_block(&if_expr.then_branch)
                && is_pure_vermilion_spec_expr(else_branch)
        }
        syn::Expr::Block(b) => b.label.is_none() && is_pure_vermilion_spec_block(&b.block),
        _ => false,
    }
}

fn extract_scalar_sig(func: &syn::ItemFn) -> Option<(Vec<(String, &'static str)>, &'static str)> {
    if func.sig.asyncness.is_some()
        || func.sig.unsafety.is_some()
        || func.sig.abi.is_some()
        || func.sig.variadic.is_some()
        || !func.sig.generics.params.is_empty()
        || func.sig.inputs.is_empty()
    {
        return None;
    }
    let syn::ReturnType::Type(_, ret_ty) = &func.sig.output else {
        return None;
    };
    let ret_name = scalar_type_name(ret_ty)?;
    let mut params = Vec::with_capacity(func.sig.inputs.len());
    for input in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = input else {
            return None;
        };
        let pname = simple_ident_pat(&pt.pat)?;
        let ty_name = scalar_type_name(&pt.ty)?;
        params.push((pname, ty_name));
    }
    Some((params, ret_name))
}

/// Synthesize a self-contained Verus + Vermilion equivalence proof file proving
/// `∀ args, left(args) == right(args)` when both functions lie in Vermilion's pure scalar
/// fragment and share identical parameter & return types.
pub fn synthesize_vermilion_equiv_harness(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
) -> Option<String> {
    let (left_params, left_ret) = extract_scalar_sig(left)?;
    let (right_params, right_ret) = extract_scalar_sig(right)?;
    if left_ret != right_ret || left_params.len() != right_params.len() {
        return None;
    }
    for ((_, lt), (_, rt)) in left_params.iter().zip(&right_params) {
        if lt != rt {
            return None;
        }
    }
    if !is_pure_vermilion_spec_block(&left.block) || !is_pure_vermilion_spec_block(&right.block) {
        return None;
    }

    let left_sig_params: Vec<String> = left_params
        .iter()
        .map(|(n, t)| format!("{n}: {t}"))
        .collect();
    let right_sig_params: Vec<String> = right_params
        .iter()
        .map(|(n, t)| format!("{n}: {t}"))
        .collect();
    let proof_params: Vec<String> = left_params
        .iter()
        .enumerate()
        .map(|(idx, (_, t))| format!("arg_{idx}: {t}"))
        .collect();
    let proof_args: Vec<String> = (0..left_params.len())
        .map(|idx| format!("arg_{idx}"))
        .collect();

    let left_body = left.block.to_token_stream().to_string();
    let right_body = right.block.to_token_stream().to_string();

    Some(format!(
        "use verus_builtin::*;\n\
         use verus_builtin_macros::*;\n\n\
         verus! {{\n\n\
         pub open spec fn __vein_left({lparams}) -> {ret} {lbody}\n\n\
         pub open spec fn __vein_right({rparams}) -> {ret} {rbody}\n\n\
         proof fn vein_equiv_proof({pparams})\n\
             ensures __vein_left({pargs}) == __vein_right({pargs}),\n\
         {{\n\
         }}\n\n\
         }} // verus!\n",
        lparams = left_sig_params.join(", "),
        rparams = right_sig_params.join(", "),
        pparams = proof_params.join(", "),
        pargs = proof_args.join(", "),
        ret = left_ret,
        lbody = left_body,
        rbody = right_body,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthesizes_vermilion_harness_for_pure_scalar_equivalence() {
        let left: syn::ItemFn = syn::parse_str(
            "pub fn in_range_a(x: u32, lo: u32, hi: u32) -> bool { !(x < lo || x > hi) }",
        )
        .unwrap();
        let right: syn::ItemFn = syn::parse_str(
            "pub fn in_range_b(v: u32, min: u32, max: u32) -> bool { v >= min && v <= max }",
        )
        .unwrap();
        let harness = synthesize_vermilion_equiv_harness(&left, &right)
            .expect("pure scalar functions should synthesize Vermilion proof harness");
        assert!(harness.contains("verus! {"));
        assert!(harness.contains("pub open spec fn __vein_left(x: u32, lo: u32, hi: u32) -> bool"));
        assert!(
            harness.contains("pub open spec fn __vein_right(v: u32, min: u32, max: u32) -> bool")
        );
        assert!(harness.contains(
            "ensures __vein_left(arg_0, arg_1, arg_2) == __vein_right(arg_0, arg_1, arg_2)"
        ));
    }

    #[test]
    fn fails_closed_on_references_or_impure_bodies() {
        let with_ref: syn::ItemFn =
            syn::parse_str("pub fn f(s: &str) -> bool { s.is_empty() }").unwrap();
        assert!(synthesize_vermilion_equiv_harness(&with_ref, &with_ref).is_none());

        let mismatched_ret: syn::ItemFn =
            syn::parse_str("pub fn g(x: u32) -> u64 { x as u64 }").unwrap();
        let right: syn::ItemFn = syn::parse_str("pub fn h(x: u32) -> u32 { x }").unwrap();
        assert!(synthesize_vermilion_equiv_harness(&mismatched_ret, &right).is_none());
    }
}
