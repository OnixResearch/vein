//! Pure, zero-I/O proof-carrying algorithmic consolidation planner and edit builder.
//!
//! Discovers cross-file/cross-crate pure function equivalence classes via `algo_equiv`,
//! selects and normalizes one `#![no_std]`-clean canonical helper per class, synthesizes a
//! Lean 4 equivalence proof (`canonical ≡ member`) for every candidate member, and builds
//! exact byte-valid `FileEdit`s strictly for members whose equivalence was kernel-verified
//! by Lean 4 (plus any explicitly opted-in `--adopt-drift` sites).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use quote::ToTokens;
use syn::visit::Visit;

use super::cross_crate::workspace_member_edit;
use super::diff::render_unified_diff;
use super::edits::{
    apply_file_edits, block_byte_span, first_sig_token_span, line_col_to_byte_offset,
    line_indent_at_offset, prune_unused_after_delegation,
};
use super::lean_proof::{
    LeanSynthesisContext, extract_lean_sig_key, sanitize_lean_ident,
    synthesize_lean_equiv_theorem_with_context,
};
use super::{FileEdit, FileEditKind, SourceKey};
use crate::algo_equiv::{AlgoEquivalenceMatch, IndexedAlgoFn, index_algo_functions};
use crate::normalize::PrimitiveConstMap;
use crate::semantic_drift::DriftSite;
use crate::workspace::WorkspaceGraph;

/// Default name of the synthesized `#![no_std]` zero-dependency shared crate.
pub const DEFAULT_SHARED_CRATE_NAME: &str = "vein-shared-core";

/// Configuration for [`plan_algo_consolidation`].
#[derive(Debug, Clone)]
pub struct AlgoConsolidateConfig {
    /// Minimum e-graph IR nodes per function (default `3`).
    pub min_nodes: usize,
    /// Minimum distinct functions in an equivalence class to consolidate (default `2`).
    pub min_cluster_size: usize,
    /// Name of the synthesized `#![no_std]` shared crate under `crates/<name>/`.
    pub shared_crate_name: String,
    /// Optional substring filter on member symbol names.
    pub symbol_filter: Option<String>,
}

impl Default for AlgoConsolidateConfig {
    fn default() -> Self {
        Self {
            min_nodes: 3,
            min_cluster_size: 2,
            shared_crate_name: DEFAULT_SHARED_CRATE_NAME.to_owned(),
            symbol_filter: None,
        }
    }
}

/// One candidate duplicate function in an algorithmic equivalence class, carrying its
/// synthesized Lean 4 proof of equivalence to the class's canonical helper.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ConsolidationMember {
    /// Deterministic unique ID (`<repo>::<path>::<line>::<symbol>`).
    pub id: String,
    pub repo: String,
    pub path: String,
    pub symbol: String,
    pub line: usize,
    pub crate_name: String,
    pub manifest_path: String,
    pub param_names: Vec<String>,
    pub lean_proof: String,
    #[serde(default)]
    pub adopted_drift: bool,
}

/// One skipped member that failed fail-closed Lean synthesis or signature checks.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct SkippedConsolidationMember {
    pub repo: String,
    pub path: String,
    pub symbol: String,
    pub line: usize,
    pub reason: String,
}

/// One algorithmic equivalence class planned for proof-carrying consolidation.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ConsolidationClass {
    pub repo: String,
    pub algo_hash: String,
    pub canonical_ir: String,
    pub signature_key: String,
    pub canonical_name: String,
    pub canonical_fn_src: String,
    pub members: Vec<ConsolidationMember>,
    pub skipped: Vec<SkippedConsolidationMember>,
}

/// Output of [`plan_algo_consolidation`] before Lean 4 kernel verification.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AlgoConsolidationPlan {
    pub shared_crate_name: String,
    pub shared_crate_ident: String,
    pub classes: Vec<ConsolidationClass>,
}

impl AlgoConsolidationPlan {
    /// Convert all candidate member proofs into [`AlgoEquivalenceMatch`] items so
    /// [`crate::extract::synthesize_lean_equiv_bundle`] can kernel-verify all members in one
    /// Lean 4 invocation.
    pub fn as_bundle_matches(&self) -> Vec<AlgoEquivalenceMatch> {
        let mut out = Vec::new();
        for cls in &self.classes {
            for m in &cls.members {
                out.push(AlgoEquivalenceMatch {
                    left_repo: cls.repo.clone(),
                    left_path: format!("crates/{}/src/lib.rs", self.shared_crate_name),
                    left_symbol: cls.canonical_name.clone(),
                    left_line: 1,
                    right_repo: m.repo.clone(),
                    right_path: m.path.clone(),
                    right_symbol: m.symbol.clone(),
                    right_line: m.line,
                    canonical_ir: cls.canonical_ir.clone(),
                    syntactic_match: false,
                    proof_test: None,
                    vermilion_proof: None,
                    lean_proof: Some(m.lean_proof.clone()),
                });
            }
        }
        out
    }
}

/// Final byte-valid edit bundle produced by [`build_algo_consolidation_edits`] strictly for
/// Lean-kernel-verified members (plus any explicitly opted-in `--adopt-drift` sites).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AlgoConsolidationEdits {
    pub shared_crate_name: String,
    pub consolidated_classes: usize,
    pub rewritten_functions: usize,
    pub adopted_drift_functions: usize,
    pub pruned_dead_items: usize,
    pub touched_crates: Vec<String>,
    pub edits: Vec<FileEdit>,
    pub unified_diff: String,
}

fn sanitize_crate_name(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('-');
        }
    }
    let trimmed = out.trim_matches(|c| c == '-' || c == '_');
    if trimmed.is_empty() {
        DEFAULT_SHARED_CRATE_NAME.to_owned()
    } else {
        trimmed.replace('_', "-")
    }
}

fn member_id(repo: &str, path: &str, line: usize, symbol: &str) -> String {
    format!("{repo}::{path}::{line}::{symbol}")
}

fn extract_simple_param_names(func: &syn::ItemFn) -> Option<Vec<String>> {
    let mut names = Vec::with_capacity(func.sig.inputs.len());
    for input in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = input else {
            return None;
        };
        let mut pat = pt.pat.as_ref();
        while let syn::Pat::Paren(pp) = pat {
            pat = &pp.pat;
        }
        let syn::Pat::Ident(pi) = pat else {
            return None;
        };
        if pi.by_ref.is_some() || pi.mutability.is_some() || pi.subpat.is_none() {
            if pi.by_ref.is_some() || pi.mutability.is_some() || pi.subpat.is_some() {
                return None;
            }
            names.push(pi.ident.to_string());
        } else {
            return None;
        }
    }
    Some(names)
}

fn fn_references_local_const(func: &syn::ItemFn, consts: &PrimitiveConstMap) -> bool {
    struct ConstFinder<'a> {
        consts: &'a PrimitiveConstMap,
        found: bool,
    }
    impl<'ast> Visit<'ast> for ConstFinder<'_> {
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            if node.qself.is_none()
                && let Some(id) = node.path.get_ident()
                && self.consts.contains_key(&id.to_string())
            {
                self.found = true;
            }
            syn::visit::visit_expr_path(self, node);
        }
    }
    let mut f = ConstFinder {
        consts,
        found: false,
    };
    f.visit_block(&func.block);
    f.found
}

/// Inline unambiguous same-file primitive `const` identifiers inside `block` (respecting
/// parameter/local shadowing) so the extracted canonical function is 100% self-contained.
fn inline_primitive_consts_in_block(
    sig: &syn::Signature,
    block: &mut syn::Block,
    consts: &PrimitiveConstMap,
) -> bool {
    let mut shadowed: BTreeSet<String> = BTreeSet::new();
    for input in &sig.inputs {
        if let syn::FnArg::Typed(pt) = input
            && let syn::Pat::Ident(pi) = pt.pat.as_ref()
        {
            shadowed.insert(pi.ident.to_string());
        }
    }
    let mut scopes = vec![shadowed];
    inline_consts_block(block, consts, &mut scopes)
}

fn bind_pat_names(pat: &syn::Pat, top: &mut BTreeSet<String>) {
    match pat {
        syn::Pat::Ident(pi) => {
            top.insert(pi.ident.to_string());
        }
        syn::Pat::Paren(pp) => bind_pat_names(&pp.pat, top),
        syn::Pat::Type(pt) => bind_pat_names(&pt.pat, top),
        syn::Pat::Reference(pr) => bind_pat_names(&pr.pat, top),
        syn::Pat::Tuple(pt) => {
            for e in &pt.elems {
                bind_pat_names(e, top);
            }
        }
        syn::Pat::TupleStruct(pts) => {
            for e in &pts.elems {
                bind_pat_names(e, top);
            }
        }
        _ => {}
    }
}

fn inline_consts_block(
    block: &mut syn::Block,
    consts: &PrimitiveConstMap,
    scopes: &mut Vec<BTreeSet<String>>,
) -> bool {
    scopes.push(BTreeSet::new());
    let mut ok = true;
    for stmt in &mut block.stmts {
        match stmt {
            syn::Stmt::Local(local) => {
                if let Some(init) = &mut local.init {
                    ok &= inline_consts_expr(&mut init.expr, consts, scopes);
                    if let Some((_, div)) = &mut init.diverge {
                        ok &= inline_consts_expr(div, consts, scopes);
                    }
                }
                if let Some(top) = scopes.last_mut() {
                    bind_pat_names(&local.pat, top);
                }
            }
            syn::Stmt::Expr(expr, _) => {
                ok &= inline_consts_expr(expr, consts, scopes);
            }
            _ => {}
        }
    }
    scopes.pop();
    ok
}

fn inline_consts_expr(
    expr: &mut syn::Expr,
    consts: &PrimitiveConstMap,
    scopes: &mut Vec<BTreeSet<String>>,
) -> bool {
    match expr {
        syn::Expr::Path(ep) if ep.qself.is_none() => {
            if let Some(ident) = ep.path.get_ident() {
                let name = ident.to_string();
                let is_shadowed = scopes.iter().rev().any(|s| s.contains(&name));
                if !is_shadowed && let Some(entry) = consts.get(&name) {
                    return match entry {
                        Some(lit) => match syn::parse_str::<syn::Expr>(&lit.rust_expr) {
                            Ok(parsed) => {
                                *expr = parsed;
                                true
                            }
                            Err(_) => false,
                        },
                        None => false,
                    };
                }
            }
            true
        }
        syn::Expr::Paren(p) => inline_consts_expr(&mut p.expr, consts, scopes),
        syn::Expr::Group(g) => inline_consts_expr(&mut g.expr, consts, scopes),
        syn::Expr::Reference(r) => inline_consts_expr(&mut r.expr, consts, scopes),
        syn::Expr::Unary(u) => inline_consts_expr(&mut u.expr, consts, scopes),
        syn::Expr::Cast(c) => inline_consts_expr(&mut c.expr, consts, scopes),
        syn::Expr::Try(t) => inline_consts_expr(&mut t.expr, consts, scopes),
        syn::Expr::Return(r) => r
            .expr
            .as_deref_mut()
            .is_none_or(|e| inline_consts_expr(e, consts, scopes)),
        syn::Expr::Binary(b) => {
            inline_consts_expr(&mut b.left, consts, scopes)
                && inline_consts_expr(&mut b.right, consts, scopes)
        }
        syn::Expr::Call(c) => {
            let mut ok = inline_consts_expr(&mut c.func, consts, scopes);
            for arg in &mut c.args {
                ok &= inline_consts_expr(arg, consts, scopes);
            }
            ok
        }
        syn::Expr::MethodCall(mc) => {
            let mut ok = inline_consts_expr(&mut mc.receiver, consts, scopes);
            for arg in &mut mc.args {
                ok &= inline_consts_expr(arg, consts, scopes);
            }
            ok
        }
        syn::Expr::Closure(cl) => {
            let mut inner = BTreeSet::new();
            for pat in &cl.inputs {
                bind_pat_names(pat, &mut inner);
            }
            scopes.push(inner);
            let ok = inline_consts_expr(&mut cl.body, consts, scopes);
            scopes.pop();
            ok
        }
        syn::Expr::Block(eb) => inline_consts_block(&mut eb.block, consts, scopes),
        syn::Expr::If(ei) => {
            let mut ok = inline_consts_expr(&mut ei.cond, consts, scopes);
            ok &= inline_consts_block(&mut ei.then_branch, consts, scopes);
            if let Some((_, els)) = &mut ei.else_branch {
                ok &= inline_consts_expr(els, consts, scopes);
            }
            ok
        }
        syn::Expr::Let(el) => inline_consts_expr(&mut el.expr, consts, scopes),
        syn::Expr::Match(em) => {
            let mut ok = inline_consts_expr(&mut em.expr, consts, scopes);
            for arm in &mut em.arms {
                let mut inner = BTreeSet::new();
                bind_pat_names(&arm.pat, &mut inner);
                scopes.push(inner);
                if let Some((_, g)) = &mut arm.guard {
                    ok &= inline_consts_expr(g, consts, scopes);
                }
                ok &= inline_consts_expr(&mut arm.body, consts, scopes);
                scopes.pop();
            }
            ok
        }
        syn::Expr::ForLoop(fl) => {
            let mut ok = inline_consts_expr(&mut fl.expr, consts, scopes);
            let mut inner = BTreeSet::new();
            bind_pat_names(&fl.pat, &mut inner);
            scopes.push(inner);
            ok &= inline_consts_block(&mut fl.body, consts, scopes);
            scopes.pop();
            ok
        }
        syn::Expr::Range(r) => {
            let ok_start = r
                .start
                .as_deref_mut()
                .is_none_or(|e| inline_consts_expr(e, consts, scopes));
            let ok_end = r
                .end
                .as_deref_mut()
                .is_none_or(|e| inline_consts_expr(e, consts, scopes));
            ok_start && ok_end
        }
        syn::Expr::Tuple(t) => {
            let mut ok = true;
            for elem in &mut t.elems {
                ok &= inline_consts_expr(elem, consts, scopes);
            }
            ok
        }
        syn::Expr::Field(f) => inline_consts_expr(&mut f.base, consts, scopes),
        _ => true,
    }
}

fn choose_canonical_name(members: &[&IndexedAlgoFn], used_names: &mut BTreeSet<String>) -> String {
    let mut freq: BTreeMap<&str, usize> = BTreeMap::new();
    for m in members {
        *freq.entry(m.symbol.as_str()).or_insert(0) += 1;
    }
    // Prefer the most frequent descriptive name (length >= 4 preferred over tiny `hex`),
    // breaking ties by length then lexicographical order.
    let best = freq
        .into_iter()
        .max_by(|(na, ca), (nb, cb)| {
            let desc_a = na.len() >= 4;
            let desc_b = nb.len() >= 4;
            (desc_a, *ca, na.len(), std::cmp::Reverse(*na)).cmp(&(
                desc_b,
                *cb,
                nb.len(),
                std::cmp::Reverse(*nb),
            ))
        })
        .map(|(n, _)| n.to_owned())
        .unwrap_or_else(|| "shared_fn".to_owned());

    let mut clean = sanitize_lean_ident(&best);
    if clean.starts_with("v_") && !best.starts_with("v_") {
        clean = best;
    }
    if used_names.insert(clean.clone()) {
        return clean;
    }
    let mut suffix = 2usize;
    loop {
        let cand = format!("{clean}_{suffix}");
        if used_names.insert(cand.clone()) {
            return cand;
        }
        suffix += 1;
    }
}

fn pick_prototype<'a>(members: &[&'a IndexedAlgoFn]) -> Option<&'a IndexedAlgoFn> {
    members
        .iter()
        .copied()
        .filter(|m| m.lean_ctx.helpers.is_empty())
        .min_by_key(|m| {
            let uses_const = fn_references_local_const(&m.item_fn, &m.lean_ctx.consts);
            let is_pub = matches!(m.item_fn.vis, syn::Visibility::Public(_));
            let tok_len = m.item_fn.to_token_stream().to_string().len();
            (
                uses_const,
                !is_pub,
                tok_len,
                m.path.as_str(),
                m.line,
                m.symbol.as_str(),
            )
        })
        .or_else(|| members.first().copied())
}

/// Collect exact byte spans `(start, end, literal_replacement)` of unambiguous same-file
/// primitive `const` references inside `block`, respecting local parameter/let/closure shadowing.
fn collect_const_replacement_spans(
    src: &str,
    sig: &syn::Signature,
    block: &syn::Block,
    consts: &PrimitiveConstMap,
) -> Option<Vec<(usize, usize, String)>> {
    let mut shadowed: BTreeSet<String> = BTreeSet::new();
    for input in &sig.inputs {
        if let syn::FnArg::Typed(pt) = input
            && let syn::Pat::Ident(pi) = pt.pat.as_ref()
        {
            shadowed.insert(pi.ident.to_string());
        }
    }
    let mut scopes = vec![shadowed];
    let mut out = Vec::new();
    if collect_const_spans_block(src, block, consts, &mut scopes, &mut out) {
        Some(out)
    } else {
        None
    }
}

fn collect_const_spans_block(
    src: &str,
    block: &syn::Block,
    consts: &PrimitiveConstMap,
    scopes: &mut Vec<BTreeSet<String>>,
    out: &mut Vec<(usize, usize, String)>,
) -> bool {
    scopes.push(BTreeSet::new());
    let mut ok = true;
    for stmt in &block.stmts {
        match stmt {
            syn::Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    ok &= collect_const_spans_expr(src, &init.expr, consts, scopes, out);
                    if let Some((_, div)) = &init.diverge {
                        ok &= collect_const_spans_expr(src, div, consts, scopes, out);
                    }
                }
                if let Some(top) = scopes.last_mut() {
                    bind_pat_names(&local.pat, top);
                }
            }
            syn::Stmt::Expr(expr, _) => {
                ok &= collect_const_spans_expr(src, expr, consts, scopes, out);
            }
            _ => {}
        }
    }
    scopes.pop();
    ok
}

fn collect_const_spans_expr(
    src: &str,
    expr: &syn::Expr,
    consts: &PrimitiveConstMap,
    scopes: &mut Vec<BTreeSet<String>>,
    out: &mut Vec<(usize, usize, String)>,
) -> bool {
    match expr {
        syn::Expr::Path(ep) if ep.qself.is_none() => {
            if let Some(ident) = ep.path.get_ident() {
                let name = ident.to_string();
                let is_shadowed = scopes.iter().rev().any(|s| s.contains(&name));
                if !is_shadowed && let Some(entry) = consts.get(&name) {
                    return match entry {
                        Some(lit) => {
                            let span = ident.span();
                            let Some(start) = line_col_to_byte_offset(src, span.start()) else {
                                return false;
                            };
                            let Some(end) = line_col_to_byte_offset(src, span.end()) else {
                                return false;
                            };
                            out.push((start, end, lit.rust_expr.clone()));
                            true
                        }
                        None => false,
                    };
                }
            }
            true
        }
        syn::Expr::Paren(p) => collect_const_spans_expr(src, &p.expr, consts, scopes, out),
        syn::Expr::Group(g) => collect_const_spans_expr(src, &g.expr, consts, scopes, out),
        syn::Expr::Reference(r) => collect_const_spans_expr(src, &r.expr, consts, scopes, out),
        syn::Expr::Unary(u) => collect_const_spans_expr(src, &u.expr, consts, scopes, out),
        syn::Expr::Cast(c) => collect_const_spans_expr(src, &c.expr, consts, scopes, out),
        syn::Expr::Try(t) => collect_const_spans_expr(src, &t.expr, consts, scopes, out),
        syn::Expr::Return(r) => r
            .expr
            .as_deref()
            .is_none_or(|e| collect_const_spans_expr(src, e, consts, scopes, out)),
        syn::Expr::Binary(b) => {
            collect_const_spans_expr(src, &b.left, consts, scopes, out)
                && collect_const_spans_expr(src, &b.right, consts, scopes, out)
        }
        syn::Expr::Call(c) => {
            let mut ok = collect_const_spans_expr(src, &c.func, consts, scopes, out);
            for arg in &c.args {
                ok &= collect_const_spans_expr(src, arg, consts, scopes, out);
            }
            ok
        }
        syn::Expr::MethodCall(mc) => {
            let mut ok = collect_const_spans_expr(src, &mc.receiver, consts, scopes, out);
            for arg in &mc.args {
                ok &= collect_const_spans_expr(src, arg, consts, scopes, out);
            }
            ok
        }
        syn::Expr::Closure(cl) => {
            let mut inner = BTreeSet::new();
            for pat in &cl.inputs {
                bind_pat_names(pat, &mut inner);
            }
            scopes.push(inner);
            let ok = collect_const_spans_expr(src, &cl.body, consts, scopes, out);
            scopes.pop();
            ok
        }
        syn::Expr::Block(eb) => collect_const_spans_block(src, &eb.block, consts, scopes, out),
        syn::Expr::If(ei) => {
            let mut ok = collect_const_spans_expr(src, &ei.cond, consts, scopes, out);
            ok &= collect_const_spans_block(src, &ei.then_branch, consts, scopes, out);
            if let Some((_, els)) = &ei.else_branch {
                ok &= collect_const_spans_expr(src, els, consts, scopes, out);
            }
            ok
        }
        syn::Expr::Let(el) => collect_const_spans_expr(src, &el.expr, consts, scopes, out),
        syn::Expr::Match(em) => {
            let mut ok = collect_const_spans_expr(src, &em.expr, consts, scopes, out);
            for arm in &em.arms {
                let mut inner = BTreeSet::new();
                bind_pat_names(&arm.pat, &mut inner);
                scopes.push(inner);
                if let Some((_, g)) = &arm.guard {
                    ok &= collect_const_spans_expr(src, g, consts, scopes, out);
                }
                ok &= collect_const_spans_expr(src, &arm.body, consts, scopes, out);
                scopes.pop();
            }
            ok
        }
        syn::Expr::ForLoop(fl) => {
            let mut ok = collect_const_spans_expr(src, &fl.expr, consts, scopes, out);
            let mut inner = BTreeSet::new();
            bind_pat_names(&fl.pat, &mut inner);
            scopes.push(inner);
            ok &= collect_const_spans_block(src, &fl.body, consts, scopes, out);
            scopes.pop();
            ok
        }
        syn::Expr::Range(r) => {
            let ok_start = r
                .start
                .as_deref()
                .is_none_or(|e| collect_const_spans_expr(src, e, consts, scopes, out));
            let ok_end = r
                .end
                .as_deref()
                .is_none_or(|e| collect_const_spans_expr(src, e, consts, scopes, out));
            ok_start && ok_end
        }
        syn::Expr::Tuple(t) => {
            let mut ok = true;
            for elem in &t.elems {
                ok &= collect_const_spans_expr(src, elem, consts, scopes, out);
            }
            ok
        }
        syn::Expr::Field(f) => collect_const_spans_expr(src, &f.base, consts, scopes, out),
        _ => true,
    }
}

fn render_canonical_from_source(
    proto: &IndexedAlgoFn,
    proto_src: &str,
    canonical_name: &str,
) -> Option<String> {
    let parsed_file = syn::parse_file(proto_src).ok()?;
    let orig_fn = find_fn_at_line(&parsed_file.items, &proto.symbol, proto.line)?;
    let sig_start = line_col_to_byte_offset(proto_src, first_sig_token_span(&orig_fn.sig).start())?;
    let (_, block_end) = block_byte_span(proto_src, &orig_fn.block).ok()?;
    let ident_start = line_col_to_byte_offset(proto_src, orig_fn.sig.ident.span().start())?;
    let ident_end = line_col_to_byte_offset(proto_src, orig_fn.sig.ident.span().end())?;
    if !(sig_start <= ident_start && ident_end <= block_end && block_end <= proto_src.len()) {
        return None;
    }

    let mut replacements = collect_const_replacement_spans(
        proto_src,
        &orig_fn.sig,
        &orig_fn.block,
        &proto.lean_ctx.consts,
    )?;
    replacements.push((ident_start, ident_end, canonical_name.to_owned()));
    replacements.sort_by_key(|b| std::cmp::Reverse(b.0));

    let mut slice = proto_src[sig_start..block_end].to_owned();
    let mut prev_start = usize::MAX;
    for (abs_start, abs_end, repl) in replacements {
        if abs_start < sig_start || abs_end > block_end || abs_end > prev_start {
            return None;
        }
        let rel_start = abs_start - sig_start;
        let rel_end = abs_end - sig_start;
        slice.replace_range(rel_start..rel_end, &repl);
        prev_start = abs_start;
    }
    Some(format!("pub {slice}"))
}

fn render_canonical_item_fn(
    proto: &IndexedAlgoFn,
    proto_src: Option<&str>,
    canonical_name: &str,
) -> Option<(syn::ItemFn, String)> {
    if !proto.lean_ctx.helpers.is_empty() {
        return None;
    }
    let rendered = if let Some(src) = proto_src
        && let Some(clean) = render_canonical_from_source(proto, src, canonical_name)
    {
        clean
    } else {
        let mut cloned = proto.item_fn.clone();
        cloned.attrs.clear();
        cloned.vis = syn::parse_str::<syn::Visibility>("pub").ok()?;
        cloned.sig.ident = syn::Ident::new(canonical_name, proc_macro2::Span::call_site());
        if !inline_primitive_consts_in_block(&cloned.sig, &mut cloned.block, &proto.lean_ctx.consts)
        {
            return None;
        }
        format_canonical_fn(&cloned)?
    };

    // Check that the rendered function still parses cleanly and is Lean-translatable with
    // an empty context (proving zero leftover local const/helper dependencies!).
    let reparsed: syn::ItemFn = syn::parse_str(&rendered).ok()?;
    let empty = LeanSynthesisContext::default();
    synthesize_lean_equiv_theorem_with_context(&reparsed, &reparsed, &empty, &empty)?;
    Some((reparsed, rendered))
}

fn format_canonical_fn(item_fn: &syn::ItemFn) -> Option<String> {
    // Emit clean, readable idiomatic Rust via `prettyplease`-free token rendering on the
    // compact pure signature + single-block body.
    let sig_tokens = item_fn.sig.to_token_stream().to_string();
    let body_tokens = item_fn.block.to_token_stream().to_string();
    let candidate = format!("pub {sig_tokens} {body_tokens}");
    // Verify round-trip parse.
    syn::parse_str::<syn::ItemFn>(&candidate).ok()?;
    Some(candidate)
}

/// Plan proof-carrying algorithmic consolidation across `sources` and `manifests`.
///
/// Returns every qualifying equivalence class along with a synthesized Lean 4 equivalence
/// theorem (`canonical ≡ member`) for each candidate member. Callers MUST kernel-verify
/// those Lean 4 theorems before passing the verified member IDs into
/// [`build_algo_consolidation_edits`].
pub fn plan_algo_consolidation(
    sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
    config: &AlgoConsolidateConfig,
) -> Result<AlgoConsolidationPlan, String> {
    let shared_crate_name = sanitize_crate_name(&config.shared_crate_name);
    let shared_crate_ident = shared_crate_name.replace('-', "_");
    let workspace = WorkspaceGraph::from_manifests(manifests);

    let flat_sources: Vec<(String, String, String)> = sources
        .iter()
        .map(|((repo, path), src)| (repo.clone(), path.clone(), src.clone()))
        .collect();
    let groups = index_algo_functions(&flat_sources, config.min_nodes);

    let mut classes = Vec::new();
    let mut used_names_per_repo: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for members in groups.into_values() {
        // Group strictly by `(repo, signature_key)` so we never mix repos or signatures.
        let mut by_repo_sig: BTreeMap<(String, String), Vec<&IndexedAlgoFn>> = BTreeMap::new();
        for m in &members {
            if let Some(filter) = &config.symbol_filter
                && !m.symbol.contains(filter.as_str())
            {
                continue;
            }
            if let Some(sig_key) = extract_lean_sig_key(&m.item_fn) {
                by_repo_sig
                    .entry((m.repo.clone(), sig_key))
                    .or_default()
                    .push(m);
            }
        }

        for ((repo, sig_key), repo_members) in by_repo_sig {
            if repo_members.len() < config.min_cluster_size {
                continue;
            }
            // Require at least 2 distinct files to warrant shared-crate consolidation.
            let distinct_files: BTreeSet<&str> =
                repo_members.iter().map(|m| m.path.as_str()).collect();
            if distinct_files.len() < 2 {
                continue;
            }
            let Some(proto) = pick_prototype(&repo_members) else {
                continue;
            };
            let used_names = used_names_per_repo.entry(repo.clone()).or_default();
            let canonical_name = choose_canonical_name(&repo_members, used_names);
            let proto_src = sources
                .get(&(proto.repo.clone(), proto.path.clone()))
                .map(String::as_str);
            let Some((canonical_fn, canonical_fn_src)) =
                render_canonical_item_fn(proto, proto_src, &canonical_name)
            else {
                continue;
            };

            let empty_ctx = LeanSynthesisContext::default();
            let mut planned_members = Vec::new();
            let mut skipped = Vec::new();

            for m in &repo_members {
                let Some(krate) = workspace.crate_for_file(&m.repo, &m.path) else {
                    skipped.push(SkippedConsolidationMember {
                        repo: m.repo.clone(),
                        path: m.path.clone(),
                        symbol: m.symbol.clone(),
                        line: m.line,
                        reason: "file is not owned by a workspace Cargo crate".to_owned(),
                    });
                    continue;
                };
                if krate.name == shared_crate_name {
                    continue;
                }
                let Some(param_names) = extract_simple_param_names(&m.item_fn) else {
                    skipped.push(SkippedConsolidationMember {
                        repo: m.repo.clone(),
                        path: m.path.clone(),
                        symbol: m.symbol.clone(),
                        line: m.line,
                        reason: "function parameter pattern is not a simple immutable identifier"
                            .to_owned(),
                    });
                    continue;
                };
                let Some(lean_proof) = synthesize_lean_equiv_theorem_with_context(
                    &canonical_fn,
                    &m.item_fn,
                    &empty_ctx,
                    &m.lean_ctx,
                ) else {
                    skipped.push(SkippedConsolidationMember {
                        repo: m.repo.clone(),
                        path: m.path.clone(),
                        symbol: m.symbol.clone(),
                        line: m.line,
                        reason: "Lean 4 equivalence proof synthesis failed closed".to_owned(),
                    });
                    continue;
                };
                planned_members.push(ConsolidationMember {
                    id: member_id(&m.repo, &m.path, m.line, &m.symbol),
                    repo: m.repo.clone(),
                    path: m.path.clone(),
                    symbol: m.symbol.clone(),
                    line: m.line,
                    crate_name: krate.name.clone(),
                    manifest_path: krate.manifest_path.clone(),
                    param_names,
                    lean_proof,
                    adopted_drift: false,
                });
            }

            if planned_members.len() < config.min_cluster_size {
                continue;
            }

            classes.push(ConsolidationClass {
                repo,
                algo_hash: proto.algo_hash.clone(),
                canonical_ir: proto.canonical_ir.clone(),
                signature_key: sig_key,
                canonical_name,
                canonical_fn_src,
                members: planned_members,
                skipped,
            });
        }
    }

    classes.sort_by(|a, b| {
        (
            std::cmp::Reverse(a.members.len()),
            a.repo.as_str(),
            a.canonical_name.as_str(),
            a.algo_hash.as_str(),
        )
            .cmp(&(
                std::cmp::Reverse(b.members.len()),
                b.repo.as_str(),
                b.canonical_name.as_str(),
                b.algo_hash.as_str(),
            ))
    });

    Ok(AlgoConsolidationPlan {
        shared_crate_name,
        shared_crate_ident,
        classes,
    })
}

fn relative_path_to_shared_crate(consumer_root_prefix: &str, shared_member_dir: &str) -> String {
    if consumer_root_prefix.is_empty() {
        return shared_member_dir.to_owned();
    }
    let consumer_parts: Vec<&str> = consumer_root_prefix
        .trim_end_matches('/')
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    let target_parts: Vec<&str> = shared_member_dir
        .trim_end_matches('/')
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    let mut common = 0usize;
    while common < consumer_parts.len()
        && common < target_parts.len()
        && consumer_parts[common] == target_parts[common]
    {
        common += 1;
    }
    let mut rel = vec![".."; consumer_parts.len().saturating_sub(common)];
    for part in &target_parts[common..] {
        rel.push(*part);
    }
    rel.join("/")
}

fn find_fn_at_line<'a>(
    items: &'a [syn::Item],
    symbol: &str,
    line: usize,
) -> Option<&'a syn::ItemFn> {
    for item in items {
        match item {
            syn::Item::Fn(f) => {
                if f.sig.ident == symbol && f.sig.ident.span().start().line == line {
                    return Some(f);
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content
                    && let Some(found) = find_fn_at_line(inner, symbol, line)
                {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

/// Build exact, non-overlapping byte-valid `FileEdit`s strictly for members whose Lean 4
/// equivalence proof appears in `verified_member_ids`, plus any explicitly opted-in
/// `adopted_drift_by_algo_hash` sites (`canonical_algo_hash -> Vec<DriftSite>`).
pub fn build_algo_consolidation_edits(
    plan: &AlgoConsolidationPlan,
    verified_member_ids: &BTreeSet<String>,
    adopted_drift_by_algo_hash: &BTreeMap<String, Vec<DriftSite>>,
    sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
) -> Result<AlgoConsolidationEdits, String> {
    let workspace = WorkspaceGraph::from_manifests(manifests);
    let shared_name = &plan.shared_crate_name;
    let shared_ident = &plan.shared_crate_ident;
    let member_dir = format!("crates/{shared_name}");

    let mut edits: Vec<FileEdit> = Vec::new();
    let mut lib_fns_by_repo: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut consumer_manifests: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut touched_crates: BTreeSet<String> = BTreeSet::new();
    let mut replaced_spans_by_file: BTreeMap<SourceKey, Vec<(usize, usize)>> = BTreeMap::new();
    let mut rewritten_functions = 0usize;
    let mut adopted_drift_functions = 0usize;
    let mut consolidated_classes = 0usize;

    // Track already-rewritten `(repo, path, line, symbol)` so no function is edited twice.
    let mut rewritten_keys: BTreeSet<(String, String, usize, String)> = BTreeSet::new();

    for cls in &plan.classes {
        let mut active_members: Vec<ConsolidationMember> = cls
            .members
            .iter()
            .filter(|m| verified_member_ids.contains(&m.id))
            .cloned()
            .collect();

        // Append any explicitly opted-in `--adopt-drift` sites targeting this canonical class.
        if let Some(drift_sites) = adopted_drift_by_algo_hash.get(&cls.algo_hash) {
            for site in drift_sites {
                if site.repo != cls.repo {
                    continue;
                }
                let key = (site.repo.clone(), site.path.clone());
                let Some(src) = sources.get(&key) else {
                    continue;
                };
                let Ok(file) = syn::parse_file(src) else {
                    continue;
                };
                let Some(item_fn) = find_fn_at_line(&file.items, &site.symbol, site.line) else {
                    continue;
                };
                let Some(param_names) = extract_simple_param_names(item_fn) else {
                    continue;
                };
                let Some(krate) = workspace.crate_for_file(&site.repo, &site.path) else {
                    continue;
                };
                if krate.name == *shared_name {
                    continue;
                }
                active_members.push(ConsolidationMember {
                    id: member_id(&site.repo, &site.path, site.line, &site.symbol),
                    repo: site.repo.clone(),
                    path: site.path.clone(),
                    symbol: site.symbol.clone(),
                    line: site.line,
                    crate_name: krate.name.clone(),
                    manifest_path: krate.manifest_path.clone(),
                    param_names,
                    lean_proof: String::new(),
                    adopted_drift: true,
                });
            }
        }

        if active_members.len() < 2 {
            continue;
        }

        let mut class_edits = Vec::new();
        let mut class_rewritten = 0usize;
        let mut class_adopted = 0usize;

        for m in &active_members {
            let fn_key = (m.repo.clone(), m.path.clone(), m.line, m.symbol.clone());
            if !rewritten_keys.insert(fn_key) {
                continue;
            }
            let file_key = (m.repo.clone(), m.path.clone());
            let Some(src) = sources.get(&file_key) else {
                continue;
            };
            let Ok(file) = syn::parse_file(src) else {
                continue;
            };
            let Some(item_fn) = find_fn_at_line(&file.items, &m.symbol, m.line) else {
                continue;
            };
            let Ok((start_byte, end_byte)) = block_byte_span(src, &item_fn.block) else {
                continue;
            };
            let indent = line_indent_at_offset(src, start_byte);
            let call_args = m.param_names.join(", ");
            let replacement = format!(
                "{{\n{indent}    {shared_ident}::{}({call_args})\n{indent}}}",
                cls.canonical_name
            );
            class_edits.push((
                file_key.clone(),
                FileEdit {
                    repo: m.repo.clone(),
                    path: m.path.clone(),
                    kind: FileEditKind::ReplaceSpan,
                    start_byte,
                    end_byte,
                    replacement,
                    description: if m.adopted_drift {
                        format!(
                            "Fix semantic drift in `{}` by delegating to `{shared_ident}::{}`",
                            m.symbol, cls.canonical_name
                        )
                    } else {
                        format!(
                            "Delegate Lean-verified `{}` to `{shared_ident}::{}`",
                            m.symbol, cls.canonical_name
                        )
                    },
                },
                (start_byte, end_byte),
                m.crate_name.clone(),
                m.manifest_path.clone(),
                m.adopted_drift,
            ));
            class_rewritten += 1;
            if m.adopted_drift {
                class_adopted += 1;
            }
        }

        if class_rewritten < 2 {
            continue;
        }

        consolidated_classes += 1;
        rewritten_functions += class_rewritten;
        adopted_drift_functions += class_adopted;
        lib_fns_by_repo
            .entry(cls.repo.clone())
            .or_default()
            .push((cls.canonical_name.clone(), cls.canonical_fn_src.clone()));

        for (file_key, edit, span, crate_name, manifest_path, _) in class_edits {
            edits.push(edit);
            replaced_spans_by_file
                .entry(file_key)
                .or_default()
                .push(span);
            touched_crates.insert(crate_name.clone());
            if let Some(krate) = workspace.crate_for_file(&cls.repo, &manifest_path) {
                let rel = relative_path_to_shared_crate(&krate.root_prefix, &member_dir);
                consumer_manifests.insert((cls.repo.clone(), manifest_path), rel);
            }
        }
    }

    // Scaffold the `#![no_std]` zero-dependency shared crate for each touched repository.
    for (repo, fns) in &lib_fns_by_repo {
        let root_key = (repo.clone(), "Cargo.toml".to_owned());
        let root_manifest = manifests.get(&root_key).ok_or_else(|| {
            format!(
                "cannot scaffold shared crate `{shared_name}` in `{repo}` without root `Cargo.toml`"
            )
        })?;
        let root_table: toml::Table = root_manifest
            .parse()
            .map_err(|e| format!("root `Cargo.toml` in `{repo}` is not valid TOML: {e}"))?;
        let workspace_table = root_table
            .get("workspace")
            .and_then(toml::Value::as_table)
            .ok_or_else(|| format!("root `Cargo.toml` in `{repo}` is not a Cargo `[workspace]`"))?;
        let ws_pkg = workspace_table
            .get("package")
            .and_then(toml::Value::as_table);

        let cargo_toml_path = format!("{member_dir}/Cargo.toml");
        let lib_rs_path = format!("{member_dir}/src/lib.rs");
        let crate_exists = manifests.contains_key(&(repo.clone(), cargo_toml_path.clone()))
            || sources.contains_key(&(repo.clone(), lib_rs_path.clone()));
        if crate_exists {
            return Err(format!(
                "shared crate directory `{member_dir}/` already exists in `{repo}`; choose a fresh `--shared-crate-name`"
            ));
        }

        let version_line = if ws_pkg.is_some_and(|p| p.contains_key("version")) {
            "version.workspace = true".to_owned()
        } else {
            "version = \"0.1.0\"".to_owned()
        };
        let edition_line = if ws_pkg.is_some_and(|p| p.contains_key("edition")) {
            "edition.workspace = true".to_owned()
        } else {
            "edition = \"2021\"".to_owned()
        };
        let mut cargo_toml =
            format!("[package]\nname = \"{shared_name}\"\n{version_line}\n{edition_line}\n");
        if ws_pkg.is_some_and(|p| p.contains_key("license")) {
            cargo_toml.push_str("license.workspace = true\n");
        }
        edits.push(FileEdit {
            repo: repo.clone(),
            path: cargo_toml_path.clone(),
            kind: FileEditKind::CreateFile,
            start_byte: 0,
            end_byte: 0,
            replacement: cargo_toml,
            description: format!(
                "Create `{cargo_toml_path}` for `#![no_std]` shared crate `{shared_name}`"
            ),
        });

        let mut lib_rs = String::new();
        let _ = writeln!(
            lib_rs,
            "//! Pure, `#![no_std]` shared primitives consolidated by `vein --consolidate-algo-equiv`."
        );
        let _ = writeln!(lib_rs, "#![no_std]");
        let _ = writeln!(lib_rs, "#![forbid(unsafe_code)]");
        for (_, fn_src) in fns {
            let _ = writeln!(lib_rs, "\n{fn_src}");
        }
        edits.push(FileEdit {
            repo: repo.clone(),
            path: lib_rs_path.clone(),
            kind: FileEditKind::CreateFile,
            start_byte: 0,
            end_byte: 0,
            replacement: lib_rs,
            description: format!(
                "Create `{lib_rs_path}` with {} Lean-verified canonical helper(s)",
                fns.len()
            ),
        });

        if let Some(ws_edit) =
            workspace_member_edit(repo, root_manifest, workspace_table, &member_dir)?
        {
            edits.push(ws_edit);
        }
        touched_crates.insert(shared_name.clone());
    }

    // Wire path dependencies into every consumer crate's `Cargo.toml`.
    for ((repo, manifest_path), rel_path) in consumer_manifests {
        let entry = format!("{shared_name} = {{ path = \"{rel_path}\" }}");
        edits.push(FileEdit {
            repo,
            path: manifest_path.clone(),
            kind: FileEditKind::EnsureDependency,
            start_byte: 0,
            end_byte: 0,
            replacement: entry,
            description: format!("Add `{shared_name}` path dependency to `{manifest_path}`"),
        });
    }

    // Prune dead private `const`s and single-leaf `use` imports left behind by delegation.
    let mut pruned_dead_items = 0usize;
    let mut prune_edits = Vec::new();
    for (file_key, spans) in &replaced_spans_by_file {
        if let Some(src) = sources.get(file_key) {
            let dead = prune_unused_after_delegation(&file_key.0, &file_key.1, src, &edits, spans);
            pruned_dead_items += dead.len();
            prune_edits.extend(dead);
        }
    }
    edits.extend(prune_edits);

    // Render deterministic unified diff across all touched files.
    let mut by_file: BTreeMap<SourceKey, Vec<&FileEdit>> = BTreeMap::new();
    for edit in &edits {
        by_file
            .entry((edit.repo.clone(), edit.path.clone()))
            .or_default()
            .push(edit);
    }
    let mut unified_diff = String::new();
    for (file_key, file_edits) in by_file {
        let orig = sources
            .get(&file_key)
            .or_else(|| manifests.get(&file_key))
            .map(String::as_str);
        let updated = apply_file_edits(orig, &file_edits)?;
        let before = orig.unwrap_or("");
        if before != updated {
            unified_diff.push_str(&render_unified_diff(&file_key.1, before, &updated));
        }
    }

    Ok(AlgoConsolidationEdits {
        shared_crate_name: shared_name.clone(),
        consolidated_classes,
        rewritten_functions,
        adopted_drift_functions,
        pruned_dead_items,
        touched_crates: touched_crates.into_iter().collect(),
        edits,
        unified_diff,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plans_and_builds_proof_carrying_consolidation_with_dead_const_pruning() {
        let mut manifests = BTreeMap::new();
        manifests.insert(
            ("ws".to_owned(), "Cargo.toml".to_owned()),
            "[workspace]\nresolver = \"2\"\nmembers = [\n  \"crates/a\",\n  \"crates/b\",\n]\n\n[workspace.package]\nversion = \"0.1.0\"\nedition = \"2024\"\nlicense = \"MIT\"\n".to_owned(),
        );
        manifests.insert(
            ("ws".to_owned(), "crates/a/Cargo.toml".to_owned()),
            "[package]\nname = \"a\"\nversion.workspace = true\nedition.workspace = true\n\n[dependencies]\n".to_owned(),
        );
        manifests.insert(
            ("ws".to_owned(), "crates/b/Cargo.toml".to_owned()),
            "[package]\nname = \"b\"\nversion.workspace = true\nedition.workspace = true\n\n[dependencies]\n".to_owned(),
        );

        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "const BLAKE3_HEX_CHARS: usize = 64;\n",
                "pub fn valid_digest(value: &str) -> bool {\n",
                "    value.len() == BLAKE3_HEX_CHARS && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_blake3_hex(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );

        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        assert_eq!(plan.classes.len(), 1);
        let cls = &plan.classes[0];
        assert_eq!(cls.members.len(), 2);

        let verified: BTreeSet<String> = cls.members.iter().map(|m| m.id.clone()).collect();
        let built = build_algo_consolidation_edits(
            &plan,
            &verified,
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap();
        assert_eq!(built.consolidated_classes, 1);
        assert_eq!(built.rewritten_functions, 2);
        assert_eq!(
            built.pruned_dead_items, 1,
            "dead `BLAKE3_HEX_CHARS` should be pruned"
        );
        assert!(
            built.unified_diff.contains("#![no_std]"),
            "{}",
            built.unified_diff
        );
        assert!(
            built
                .unified_diff
                .contains("digest-core = { path = \"../digest-core\" }"),
            "{}",
            built.unified_diff
        );
        assert!(
            built.unified_diff.contains("\"crates/digest-core\""),
            "{}",
            built.unified_diff
        );
    }
}
