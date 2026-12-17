//! Pure, zero-I/O proof-carrying algorithmic consolidation planner and edit builder.
//!
//! Discovers cross-file/cross-crate pure function equivalence classes via `algo_equiv`,
//! selects and normalizes one `#![no_std]`-clean canonical helper per class, synthesizes a
//! Lean 4 equivalence proof (`canonical ≡ member`) for every candidate member, and builds
//! exact byte-valid `FileEdit`s strictly for members whose equivalence was kernel-verified
//! by Lean 4 (plus any explicitly opted-in `--adopt-drift` sites).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::ext::IdentExt;
use syn::visit::Visit;

use super::acyclicity::adj_would_create_cycle;
use super::cross_crate::workspace_member_edit;
use super::diff::render_unified_diff;
use super::edits::{
    apply_file_edits, block_byte_span, collect_stream_idents, file_docs_reference_ident,
    first_sig_token_span, fn_item_start_byte, has_only_doc_attrs, item_deletion_spans,
    items_have_out_of_line_mod_or_include, line_col_to_byte_offset, line_indent_at_offset,
    prune_unused_after_delegation, token_stream_byte_span,
};
use super::equivalence::inline_format_captures;
use super::lean_proof::{
    LeanSynthesisContext, check_lean_proof_soundness_tokens, extract_lean_sig_key,
    sanitize_lean_ident, synthesize_lean_equiv_bundle, synthesize_lean_equiv_theorem_with_context,
};
use super::{FileEdit, FileEditKind, SourceKey};
use crate::algo_equiv::{AlgoEquivalenceMatch, IndexedAlgoFn, index_algo_functions, lower_item_fn};
use crate::normalize::PrimitiveConstMap;
use crate::semantic_drift::DriftSite;
use crate::workspace::WorkspaceGraph;

/// Default name of the synthesized `#![no_std]` zero-dependency shared crate.
pub const DEFAULT_SHARED_CRATE_NAME: &str = "vein-shared-core";

/// Configuration for [`plan_algo_consolidation`] and [`plan_algo_consolidation_against_fleet`].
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
    /// Inline direct calls to private (`Visibility::Inherited`) wrappers and delete the
    /// wrapper definition when provably safe (default `false`).
    pub inline_private: bool,
    /// Consolidate incrementally into an existing `crates/<shared_crate_name>/` crate,
    /// reusing matching `pub fn` helpers and appending new ones (default `false`).
    pub into_existing_crate: bool,
    /// Hierarchically factor canonical functions inside the shared crate when a
    /// specialization or predicate refinement is proven equivalent via `algo_equiv` and
    /// `lean_proof` (default `true`).
    pub factor_shared_crate: bool,
    /// Emit a persistent Lean 4 equivalence certificate bundle at
    /// `crates/<shared>/proofs/EquivCerts.lean` when verified members are consolidated
    /// (default `true`).
    pub emit_proof_cert: bool,
    /// Emit `#![no_std]`-compatible `#[cfg(test)] mod witness_tests` assertions in
    /// `crates/<shared>/src/lib.rs` for drift witnesses or adopted drift classes (default `true`).
    pub emit_witness_tests: bool,
    /// Automatically synthesize parameterized `#![no_std]` base helpers for groups of >=2
    /// non-reused classes differing only by a single integer or `&str` literal (default `true`).
    pub synthesize_param_bases: bool,
    /// Declarative canonical function name overrides (`member_symbol -> preferred_name` or
    /// `<crate>::<preferred_name>`).
    pub canonical_overrides: BTreeMap<String, String>,
    /// Symbol names excluded from consolidation planning.
    pub exclude_symbols: BTreeSet<String>,
}

impl Default for AlgoConsolidateConfig {
    fn default() -> Self {
        Self {
            min_nodes: 3,
            min_cluster_size: 2,
            shared_crate_name: DEFAULT_SHARED_CRATE_NAME.to_owned(),
            symbol_filter: None,
            inline_private: false,
            into_existing_crate: false,
            factor_shared_crate: true,
            emit_proof_cert: true,
            emit_witness_tests: true,
            synthesize_param_bases: true,
            canonical_overrides: BTreeMap::new(),
            exclude_symbols: BTreeSet::new(),
        }
    }
}

/// One source file from an external fleet leaf crate whose exported `pub fn` helpers can be
/// delegated to directly across repositories.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct FleetLeafSource {
    pub crate_name: String,
    pub dep_spec: String,
    pub rel_path: String,
    pub source: String,
}

/// A parameterized `#![no_std]` base helper automatically synthesized to factor a group of
/// two or more consolidated classes whose canonical ASTs differ by a single literal.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct SynthesizedBaseHelper {
    pub repo: String,
    pub name: String,
    pub fn_src: String,
    pub signature_key: String,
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
    /// True when this class reuses an existing `pub fn` already defined in
    /// `crates/<shared_crate_name>/src/lib.rs` (via `into_existing_crate`) or an external
    /// fleet leaf crate (via [`plan_algo_consolidation_against_fleet`]).
    #[serde(default)]
    pub reused_existing: bool,
    /// Name of the sibling helper in the shared crate that `canonical_fn_src` calls when
    /// hierarchical factoring rewrote this function's body.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub factored_from: Option<String>,
    /// Self-contained unfactored `pub fn` source kept as a fail-closed fallback if the
    /// `factored_from` target is not emitted under partial verification.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unfactored_fn_src: Option<String>,
    /// External fleet leaf crate name when this class delegates directly to an external
    /// crate instead of a local shared crate.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub external_crate_name: Option<String>,
    /// Cargo dependency specification for `external_crate_name` (e.g. `{ path = "..." }` or
    /// `{ git = "..." }`), or empty string to delegate only when already a direct dependency.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub external_dep_spec: Option<String>,
}

/// Output of [`plan_algo_consolidation`] or [`plan_algo_consolidation_against_fleet`] before
/// Lean 4 kernel verification.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AlgoConsolidationPlan {
    pub shared_crate_name: String,
    pub shared_crate_ident: String,
    pub classes: Vec<ConsolidationClass>,
    #[serde(default)]
    pub inline_private: bool,
    #[serde(default)]
    pub into_existing_crate: bool,
    #[serde(default)]
    pub emit_proof_cert: bool,
    #[serde(default)]
    pub emit_witness_tests: bool,
    #[serde(default)]
    pub synthesized_bases: Vec<SynthesizedBaseHelper>,
}

impl AlgoConsolidationPlan {
    /// Convert all candidate member proofs into [`AlgoEquivalenceMatch`] items so
    /// [`crate::extract::synthesize_lean_equiv_bundle`] can kernel-verify all members in one
    /// Lean 4 invocation.
    pub fn as_bundle_matches(&self) -> Vec<AlgoEquivalenceMatch> {
        let mut out = Vec::new();
        for cls in &self.classes {
            let left_path = match &cls.external_crate_name {
                Some(ext) => format!("crates/{ext}/src/lib.rs"),
                None => format!("crates/{}/src/lib.rs", self.shared_crate_name),
            };
            for m in &cls.members {
                out.push(AlgoEquivalenceMatch {
                    left_repo: cls.repo.clone(),
                    left_path: left_path.clone(),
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

/// Final byte-valid edit bundle produced by [`build_algo_consolidation_edits`] /
/// [`build_algo_consolidation_edits_with_witnesses`] strictly for Lean-kernel-verified members
/// (plus any explicitly opted-in `--adopt-drift` sites).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AlgoConsolidationEdits {
    pub shared_crate_name: String,
    pub consolidated_classes: usize,
    pub rewritten_functions: usize,
    pub adopted_drift_functions: usize,
    #[serde(default)]
    pub inlined_wrappers: usize,
    pub pruned_dead_items: usize,
    pub touched_crates: Vec<String>,
    pub edits: Vec<FileEdit>,
    pub unified_diff: String,
    #[serde(default)]
    pub proof_cert_path: Option<String>,
    #[serde(default)]
    pub emitted_witness_tests: usize,
    #[serde(default)]
    pub synthesized_base_helpers: usize,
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

fn choose_canonical_name(
    members: &[&IndexedAlgoFn],
    canonical_overrides: &BTreeMap<String, String>,
    used_names: &mut BTreeSet<String>,
) -> String {
    let mut matching_overrides: Vec<(&str, &str)> = members
        .iter()
        .filter_map(|m| {
            canonical_overrides
                .get(&m.symbol)
                .map(|raw| (m.symbol.as_str(), raw.as_str()))
        })
        .collect();
    matching_overrides.sort_unstable();

    let override_name = matching_overrides.into_iter().find_map(|(_, raw)| {
        let stripped = raw.rsplit("::").next().unwrap_or(raw).trim();
        (!stripped.is_empty()).then(|| stripped.to_owned())
    });

    let best = override_name.unwrap_or_else(|| {
        let mut freq: BTreeMap<&str, usize> = BTreeMap::new();
        for m in members {
            *freq.entry(m.symbol.as_str()).or_insert(0) += 1;
        }
        // Prefer the most frequent descriptive name (length >= 4 preferred over tiny `hex`),
        // breaking ties by length then lexicographical order.
        freq.into_iter()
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
            .unwrap_or_else(|| "shared_fn".to_owned())
    });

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

fn fn_is_no_std_clean(func: &syn::ItemFn) -> bool {
    struct NoStdVisitor {
        clean: bool,
    }
    impl<'ast> Visit<'ast> for NoStdVisitor {
        fn visit_path(&mut self, node: &'ast syn::Path) {
            if let Some(first) = node.segments.first() {
                let head = first.ident.to_string();
                if matches!(head.as_str(), "std" | "alloc") {
                    self.clean = false;
                }
                if node.segments.len() == 1
                    && matches!(
                        head.as_str(),
                        "String" | "Vec" | "Box" | "HashMap" | "HashSet" | "BTreeMap" | "BTreeSet"
                    )
                {
                    self.clean = false;
                }
            }
            syn::visit::visit_path(self, node);
        }

        fn visit_macro(&mut self, node: &'ast syn::Macro) {
            if let Some(last) = node.path.segments.last()
                && matches!(
                    last.ident.to_string().as_str(),
                    "format" | "vec" | "println" | "eprintln" | "print" | "eprint" | "dbg"
                )
            {
                self.clean = false;
            }
            syn::visit::visit_macro(self, node);
        }

        fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
            if matches!(
                node.method.to_string().as_str(),
                "to_string" | "to_owned" | "into_string"
            ) {
                self.clean = false;
            }
            syn::visit::visit_expr_method_call(self, node);
        }
    }
    let mut visitor = NoStdVisitor { clean: true };
    visitor.visit_item_fn(func);
    visitor.clean
}

fn fn_no_for_loop_mutation(func: &syn::ItemFn) -> bool {
    struct ImperativeVisitor {
        pure_expr: bool,
    }
    impl<'ast> Visit<'ast> for ImperativeVisitor {
        fn visit_expr_for_loop(&mut self, _: &'ast syn::ExprForLoop) {
            self.pure_expr = false;
        }
        fn visit_expr_while(&mut self, _: &'ast syn::ExprWhile) {
            self.pure_expr = false;
        }
        fn visit_expr_loop(&mut self, _: &'ast syn::ExprLoop) {
            self.pure_expr = false;
        }
        fn visit_expr_assign(&mut self, _: &'ast syn::ExprAssign) {
            self.pure_expr = false;
        }
        fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
            if matches!(
                node.op,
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
            ) {
                self.pure_expr = false;
            }
            syn::visit::visit_expr_binary(self, node);
        }
        fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
            if node.mutability.is_some() {
                self.pure_expr = false;
            }
            syn::visit::visit_pat_ident(self, node);
        }
    }
    let mut visitor = ImperativeVisitor { pure_expr: true };
    visitor.visit_block(&func.block);
    visitor.pure_expr
}

fn fn_ast_node_count(func: &syn::ItemFn) -> usize {
    struct NodeCounter {
        count: usize,
    }
    impl<'ast> Visit<'ast> for NodeCounter {
        fn visit_expr(&mut self, node: &'ast syn::Expr) {
            self.count += 1;
            syn::visit::visit_expr(self, node);
        }
        fn visit_stmt(&mut self, node: &'ast syn::Stmt) {
            self.count += 1;
            syn::visit::visit_stmt(self, node);
        }
        fn visit_pat(&mut self, node: &'ast syn::Pat) {
            self.count += 1;
            syn::visit::visit_pat(self, node);
        }
    }
    let mut counter = NodeCounter { count: 0 };
    counter.visit_block(&func.block);
    counter.count
}

fn pick_prototype<'a>(members: &[&'a IndexedAlgoFn]) -> Option<&'a IndexedAlgoFn> {
    members
        .iter()
        .copied()
        .filter(|m| m.lean_ctx.helpers.is_empty())
        .min_by_key(|m| {
            let is_no_std_clean = fn_is_no_std_clean(&m.item_fn);
            let is_const_fn = m.item_fn.sig.constness.is_some();
            let no_for_loop_mutation = fn_no_for_loop_mutation(&m.item_fn);
            let ast_node_count = fn_ast_node_count(&m.item_fn);
            let line_count = m.line_count;
            (
                !is_no_std_clean,
                !is_const_fn,
                !no_for_loop_mutation,
                ast_node_count,
                line_count,
                m.symbol.as_str(),
                m.path.as_str(),
                m.line,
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

// ---------------------------------------------------------------------------
// Existing shared-crate inspection & hierarchical factoring
// ---------------------------------------------------------------------------

/// Collect all top-level item names and top-level `pub fn` names from a Rust source file.
fn collect_top_level_names(src: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut all_names = BTreeSet::new();
    let mut pub_fn_names = BTreeSet::new();
    let Ok(file) = syn::parse_file(src) else {
        return (all_names, pub_fn_names);
    };
    for item in &file.items {
        match item {
            syn::Item::Fn(f) => {
                let name = f.sig.ident.unraw().to_string();
                if matches!(f.vis, syn::Visibility::Public(_)) {
                    pub_fn_names.insert(name.clone());
                }
                all_names.insert(name);
            }
            syn::Item::Const(c) => {
                all_names.insert(c.ident.unraw().to_string());
            }
            syn::Item::Static(s) => {
                all_names.insert(s.ident.unraw().to_string());
            }
            syn::Item::Struct(s) => {
                all_names.insert(s.ident.unraw().to_string());
            }
            syn::Item::Enum(e) => {
                all_names.insert(e.ident.unraw().to_string());
            }
            syn::Item::Type(t) => {
                all_names.insert(t.ident.unraw().to_string());
            }
            syn::Item::Trait(t) => {
                all_names.insert(t.ident.unraw().to_string());
            }
            syn::Item::Mod(m) => {
                all_names.insert(m.ident.unraw().to_string());
            }
            _ => {}
        }
    }
    (all_names, pub_fn_names)
}

/// Split a `LeanTy` signature key `"(T1, T2) -> R"` into `(param_types, ret_type)`.
fn parse_sig_key(sig_key: &str) -> Option<(Vec<String>, String)> {
    let (params_part, ret_part) = sig_key.split_once("->")?;
    let inner = params_part.trim().strip_prefix('(')?.strip_suffix(')')?;
    let mut params = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '(' | '<' | '[' => depth += 1,
            ')' | '>' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let seg = inner[start..idx].trim();
                if !seg.is_empty() {
                    params.push(seg.to_owned());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        params.push(tail.to_owned());
    }
    Some((params, ret_part.trim().to_owned()))
}

const MAX_FACTOR_LITERALS_PER_KIND: usize = 16;

/// Collect candidate primitive literal expressions from `block` grouped by literal category.
fn collect_candidate_literals(block: &syn::Block) -> BTreeMap<&'static str, BTreeSet<String>> {
    struct LitCollector {
        out: BTreeMap<&'static str, BTreeSet<String>>,
    }

    impl LitCollector {
        fn push(&mut self, kind: &'static str, val: String) {
            let set = self.out.entry(kind).or_default();
            if set.len() < MAX_FACTOR_LITERALS_PER_KIND {
                set.insert(val);
            }
        }
    }

    impl<'ast> Visit<'ast> for LitCollector {
        fn visit_expr_unary(&mut self, node: &'ast syn::ExprUnary) {
            if matches!(node.op, syn::UnOp::Neg(_))
                && let syn::Expr::Lit(el) = node.expr.as_ref()
                && let syn::Lit::Int(li) = &el.lit
            {
                self.push("SINT", format!("-{}", li.to_token_stream()));
                return;
            }
            syn::visit::visit_expr_unary(self, node);
        }

        fn visit_lit(&mut self, lit: &'ast syn::Lit) {
            match lit {
                syn::Lit::Int(li) => self.push("INT", li.to_token_stream().to_string()),
                syn::Lit::Str(ls) => self.push("&str", ls.to_token_stream().to_string()),
                syn::Lit::Byte(lb) => self.push("U8", lb.to_token_stream().to_string()),
                syn::Lit::ByteStr(lbs) => self.push("&[u8]", lbs.to_token_stream().to_string()),
                syn::Lit::Char(lc) => self.push("Char", lc.to_token_stream().to_string()),
                syn::Lit::Bool(lb) => self.push("Bool", lb.value.to_string()),
                _ => {}
            }
        }
    }

    let mut collector = LitCollector {
        out: BTreeMap::new(),
    };
    collector.visit_block(block);
    collector.out
}

fn candidate_literals_for_type(
    lit_map: &BTreeMap<&'static str, BTreeSet<String>>,
    ty_key: &str,
) -> Vec<String> {
    let mut out = BTreeSet::new();
    match ty_key {
        "&str" | "&[u8]" | "Char" | "Bool" => {
            if let Some(s) = lit_map.get(ty_key) {
                out.extend(s.iter().cloned());
            }
        }
        "U8" => {
            if let Some(s) = lit_map.get("U8") {
                out.extend(s.iter().cloned());
            }
            if let Some(s) = lit_map.get("INT") {
                out.extend(s.iter().cloned());
            }
        }
        "U16" | "U32" | "U64" | "Usize" => {
            if let Some(s) = lit_map.get("INT") {
                out.extend(s.iter().cloned());
            }
        }
        "I8" | "I16" | "I32" | "I64" | "Isize" => {
            if let Some(s) = lit_map.get("INT") {
                out.extend(s.iter().cloned());
            }
            if let Some(s) = lit_map.get("SINT") {
                out.extend(s.iter().cloned());
            }
        }
        _ => {}
    }
    out.into_iter().collect()
}

fn replace_fn_body_src(fn_src: &str, new_body_expr: &str) -> Option<(syn::ItemFn, String)> {
    let parsed: syn::ItemFn = syn::parse_str(fn_src).ok()?;
    let (block_start, block_end) = block_byte_span(fn_src, &parsed.block).ok()?;
    let mut out = String::with_capacity(fn_src.len());
    out.push_str(&fn_src[..block_start]);
    out.push_str("{\n    ");
    out.push_str(new_body_expr);
    out.push_str("\n}");
    out.push_str(&fn_src[block_end..]);
    let reparsed: syn::ItemFn = syn::parse_str(&out).ok()?;
    Some((reparsed, out))
}

fn expr_source_slice(fn_src: &str, expr: &syn::Expr) -> String {
    if let Some((start, end)) = token_stream_byte_span(fn_src, expr.to_token_stream())
        && let Some(slice) = fn_src.get(start..end)
        && syn::parse_str::<syn::Expr>(slice).is_ok()
    {
        return slice.to_owned();
    }
    expr.to_token_stream().to_string()
}

fn strip_parens_ref(mut expr: &syn::Expr) -> &syn::Expr {
    loop {
        match expr {
            syn::Expr::Paren(p) => expr = &p.expr,
            syn::Expr::Group(g) => expr = &g.expr,
            _ => return expr,
        }
    }
}

fn split_bool_terms_expr(
    fn_src: &str,
    expr: &syn::Expr,
    is_and: bool,
    out: &mut Vec<(syn::Expr, String)>,
) {
    let inner = strip_parens_ref(expr);
    if let syn::Expr::Binary(bin) = inner {
        let matches_op = if is_and {
            matches!(bin.op, syn::BinOp::And(_))
        } else {
            matches!(bin.op, syn::BinOp::Or(_))
        };
        if matches_op {
            split_bool_terms_expr(fn_src, &bin.left, is_and, out);
            split_bool_terms_expr(fn_src, &bin.right, is_and, out);
            return;
        }
    }
    out.push((inner.clone(), expr_source_slice(fn_src, inner)));
}

fn block_is_return_bool(block: &syn::Block, expected: bool) -> bool {
    if block.stmts.len() != 1 {
        return false;
    }
    let expr = match &block.stmts[0] {
        syn::Stmt::Expr(syn::Expr::Return(ret), _) => ret.expr.as_deref(),
        _ => None,
    };
    matches!(
        expr.map(strip_parens_ref),
        Some(syn::Expr::Lit(el)) if matches!(&el.lit, syn::Lit::Bool(lb) if lb.value == expected)
    )
}

fn negate_guard_expr(fn_src: &str, cond: &syn::Expr) -> Option<(syn::Expr, String)> {
    let inner = strip_parens_ref(cond);
    if let syn::Expr::Unary(u) = inner
        && matches!(u.op, syn::UnOp::Not(_))
    {
        let pos = strip_parens_ref(&u.expr);
        return Some((pos.clone(), expr_source_slice(fn_src, pos)));
    }
    if let syn::Expr::Binary(b) = inner
        && matches!(b.op, syn::BinOp::Ne(_))
    {
        let lhs_src = expr_source_slice(fn_src, &b.left);
        let rhs_src = expr_source_slice(fn_src, &b.right);
        let eq_src = format!("{lhs_src} == {rhs_src}");
        if let Ok(parsed) = syn::parse_str::<syn::Expr>(&eq_src) {
            return Some((parsed, eq_src));
        }
    }
    let cond_src = expr_source_slice(fn_src, inner);
    let neg_src = format!("!({cond_src})");
    let parsed = syn::parse_str::<syn::Expr>(&neg_src).ok()?;
    Some((parsed, neg_src))
}

fn extract_bool_terms_from_block(
    fn_src: &str,
    block: &syn::Block,
    is_and: bool,
) -> Option<Vec<(syn::Expr, String)>> {
    if block.stmts.is_empty() {
        return None;
    }
    let mut terms = Vec::new();
    let last_idx = block.stmts.len() - 1;
    for stmt in &block.stmts[..last_idx] {
        let syn::Stmt::Expr(syn::Expr::If(ei), _) = stmt else {
            return None;
        };
        if ei.else_branch.is_some() {
            return None;
        }
        // `if !cond { return false; }` contributes `cond` to an `&&` chain;
        // `if cond { return true; }` contributes `cond` to an `||` chain.
        if is_and && block_is_return_bool(&ei.then_branch, false) {
            let (pos_expr, _) = negate_guard_expr(fn_src, &ei.cond)?;
            split_bool_terms_expr(fn_src, &pos_expr, true, &mut terms);
        } else if !is_and && block_is_return_bool(&ei.then_branch, true) {
            split_bool_terms_expr(fn_src, &ei.cond, false, &mut terms);
        } else {
            return None;
        }
    }
    let tail_expr = match &block.stmts[last_idx] {
        syn::Stmt::Expr(syn::Expr::Return(ret), _) => ret.expr.as_deref()?,
        syn::Stmt::Expr(expr, None) => expr,
        _ => return None,
    };
    split_bool_terms_expr(fn_src, tail_expr, is_and, &mut terms);
    if terms.len() >= 2 && terms.len() <= 8 {
        Some(terms)
    } else {
        None
    }
}

fn wrap_term_for_bool_op(expr: &syn::Expr, rendered: &str, is_and: bool) -> String {
    let needs_parens = match strip_parens_ref(expr) {
        syn::Expr::Binary(b) => is_and && matches!(b.op, syn::BinOp::Or(_)),
        syn::Expr::If(_)
        | syn::Expr::Match(_)
        | syn::Expr::Let(_)
        | syn::Expr::Closure(_)
        | syn::Expr::Assign(_)
        | syn::Expr::Range(_) => true,
        _ => false,
    };
    if needs_parens {
        format!("({rendered})")
    } else {
        rendered.to_owned()
    }
}

struct SharedFnEntry {
    name: String,
    param_names: Vec<String>,
    param_types: Vec<String>,
    ret_type: String,
    algo_hash: String,
    ir_node_count: usize,
    unfactored_ast: syn::ItemFn,
    egraph_self_contained: bool,
    class_idx: Option<usize>,
}

struct PlannedClassMeta {
    unfactored_ast: syn::ItemFn,
    member_asts: Vec<(syn::ItemFn, LeanSynthesisContext)>,
}

fn algo_hash_for_standalone_fn(item_fn: &syn::ItemFn) -> Option<String> {
    let src = item_fn.to_token_stream().to_string();
    let groups = index_algo_functions(&[("__s".to_owned(), "s.rs".to_owned(), src)], 1);
    let expected = item_fn.sig.ident.to_string();
    for members in groups.into_values() {
        for m in members {
            if m.symbol == expected {
                return Some(m.algo_hash);
            }
        }
    }
    None
}

fn verify_factored_algo_equiv(
    factored_ast: &syn::ItemFn,
    unfactored_ast: &syn::ItemFn,
    target_unfactored_ast: &syn::ItemFn,
) -> bool {
    let file_a = format!(
        "{}\n{}\n",
        target_unfactored_ast.to_token_stream(),
        factored_ast.to_token_stream()
    );
    let file_b = format!("{}\n", unfactored_ast.to_token_stream());
    let groups = index_algo_functions(
        &[
            ("__factored".to_owned(), "a.rs".to_owned(), file_a),
            ("__unfactored".to_owned(), "b.rs".to_owned(), file_b),
        ],
        1,
    );
    let fname = factored_ast.sig.ident.to_string();
    for members in groups.into_values() {
        let has_factored = members
            .iter()
            .any(|m| m.repo == "__factored" && m.symbol == fname);
        let has_unfactored = members
            .iter()
            .any(|m| m.repo == "__unfactored" && m.symbol == fname);
        if has_factored && has_unfactored {
            return true;
        }
    }
    false
}

struct FactorVerifyInput<'a> {
    fn_name: &'a String,
    unfactored_ast: &'a syn::ItemFn,
    member_asts: &'a [(syn::ItemFn, LeanSynthesisContext)],
    current_helpers: &'a BTreeMap<String, syn::ItemFn>,
    call_edges: &'a BTreeMap<String, BTreeSet<String>>,
    pre_verified_egraph: bool,
}

fn verify_factored_candidate(
    input: &FactorVerifyInput<'_>,
    target: &SharedFnEntry,
    factored_ast: &syn::ItemFn,
) -> Option<Vec<String>> {
    if target.name == *input.fn_name
        || adj_would_create_cycle(input.call_edges, input.fn_name, &target.name)
    {
        return None;
    }
    if input.unfactored_ast.sig.constness.is_some() && target.unfactored_ast.sig.constness.is_none()
    {
        return None;
    }

    // 1. E-graph equivalence verification via `algo_equiv`.
    let egraph_ok = if target.egraph_self_contained {
        verify_factored_algo_equiv(factored_ast, input.unfactored_ast, &target.unfactored_ast)
    } else {
        input.pre_verified_egraph
    };
    if !egraph_ok {
        return None;
    }

    // 2. Lean 4 equivalence verification (`factored ≡ unfactored` AND `factored ≡ member` for
    //    every member of this class) using the actual current shared-crate helper ASTs.
    let mut helpers = input.current_helpers.clone();
    helpers.remove(input.fn_name.as_str());
    let factored_ctx = LeanSynthesisContext::new(PrimitiveConstMap::new(), helpers);
    let empty_ctx = LeanSynthesisContext::default();
    let self_proof = synthesize_lean_equiv_theorem_with_context(
        factored_ast,
        input.unfactored_ast,
        &factored_ctx,
        &empty_ctx,
    )?;
    if check_lean_proof_soundness_tokens(&self_proof).is_err() {
        return None;
    }

    let mut new_member_proofs = Vec::with_capacity(input.member_asts.len());
    for (member_fn, member_ctx) in input.member_asts {
        let proof = synthesize_lean_equiv_theorem_with_context(
            factored_ast,
            member_fn,
            &factored_ctx,
            member_ctx,
        )?;
        if check_lean_proof_soundness_tokens(&proof).is_err() {
            return None;
        }
        new_member_proofs.push(proof);
    }
    Some(new_member_proofs)
}

fn try_literal_specialization(
    entry: &SharedFnEntry,
    unfactored_src: &str,
    targets: &[SharedFnEntry],
    verify: &FactorVerifyInput<'_>,
) -> Option<(String, syn::ItemFn, String, Vec<String>)> {
    let lit_map = collect_candidate_literals(&entry.unfactored_ast.block);
    if lit_map.is_empty() {
        return None;
    }
    for target in targets {
        if target.name == entry.name
            || target.ret_type != entry.ret_type
            || target.param_types.len() != entry.param_types.len() + 1
        {
            continue;
        }
        for lit_pos in 0..target.param_types.len() {
            let remaining_match = target
                .param_types
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != lit_pos)
                .map(|(_, ty)| ty.as_str())
                .eq(entry.param_types.iter().map(String::as_str));
            if !remaining_match {
                continue;
            }
            let lits = candidate_literals_for_type(&lit_map, &target.param_types[lit_pos]);
            for lit_src in lits {
                let mut args = Vec::with_capacity(target.param_types.len());
                let mut p_idx = 0usize;
                for pos in 0..target.param_types.len() {
                    if pos == lit_pos {
                        args.push(lit_src.clone());
                    } else {
                        args.push(entry.param_names[p_idx].clone());
                        p_idx += 1;
                    }
                }
                let call_expr = format!("{}({})", target.name, args.join(", "));
                let Some((factored_ast, factored_src)) =
                    replace_fn_body_src(unfactored_src, &call_expr)
                else {
                    continue;
                };
                if let Some(member_proofs) =
                    verify_factored_candidate(verify, target, &factored_ast)
                {
                    return Some((
                        target.name.clone(),
                        factored_ast,
                        factored_src,
                        member_proofs,
                    ));
                }
            }
        }
    }
    None
}

fn try_bool_refinement(
    entry: &SharedFnEntry,
    unfactored_src: &str,
    targets: &[SharedFnEntry],
    verify: &FactorVerifyInput<'_>,
) -> Option<(String, syn::ItemFn, String, Vec<String>)> {
    if entry.ret_type != "Bool" {
        return None;
    }
    let same_sig_targets: Vec<&SharedFnEntry> = targets
        .iter()
        .filter(|t| {
            t.name != entry.name
                && t.ret_type == "Bool"
                && t.param_types == entry.param_types
                && t.ir_node_count < entry.ir_node_count
        })
        .collect();
    if same_sig_targets.is_empty() {
        return None;
    }

    for is_and in [true, false] {
        let Some(terms) =
            extract_bool_terms_from_block(unfactored_src, &entry.unfactored_ast.block, is_and)
        else {
            continue;
        };
        let op_str = if is_and { " && " } else { " || " };
        let k = terms.len();
        // Order masks by largest covered term count first, then deterministically by mask value.
        let mut masks: Vec<usize> = (1usize..((1usize << k) - 1)).collect();
        masks.sort_by_key(|&m| (std::cmp::Reverse(m.count_ones()), m));

        for mask in masks {
            let mut sub_parts = Vec::new();
            let mut rem_parts = Vec::new();
            for (idx, (expr, src_str)) in terms.iter().enumerate() {
                let wrapped = wrap_term_for_bool_op(expr, src_str, is_and);
                if (mask & (1usize << idx)) != 0 {
                    sub_parts.push(wrapped);
                } else {
                    rem_parts.push(wrapped);
                }
            }
            if sub_parts.is_empty() || rem_parts.is_empty() {
                continue;
            }
            let sub_expr = sub_parts.join(op_str);
            let Some((sub_fn, _)) = replace_fn_body_src(unfactored_src, &sub_expr) else {
                continue;
            };
            let Some(sub_hash) = algo_hash_for_standalone_fn(&sub_fn) else {
                continue;
            };

            let mut matched_targets: Vec<&SharedFnEntry> = same_sig_targets
                .iter()
                .copied()
                .filter(|t| t.algo_hash == sub_hash)
                .collect();
            matched_targets.sort_by(|a, b| {
                (std::cmp::Reverse(a.ir_node_count), a.name.as_str())
                    .cmp(&(std::cmp::Reverse(b.ir_node_count), b.name.as_str()))
            });

            for target in matched_targets {
                let call = format!("{}({})", target.name, entry.param_names.join(", "));
                let mut combined = Vec::with_capacity(1 + rem_parts.len());
                combined.push(call);
                combined.extend(rem_parts.iter().cloned());
                let body_expr = combined.join(op_str);
                let Some((factored_ast, factored_src)) =
                    replace_fn_body_src(unfactored_src, &body_expr)
                else {
                    continue;
                };
                let verify_with_pre = FactorVerifyInput {
                    pre_verified_egraph: true,
                    ..*verify
                };
                if let Some(member_proofs) =
                    verify_factored_candidate(&verify_with_pre, target, &factored_ast)
                {
                    return Some((
                        target.name.clone(),
                        factored_ast,
                        factored_src,
                        member_proofs,
                    ));
                }
            }
        }
    }
    None
}

const MAX_PARAM_SYNTH_LITERALS: usize = 12;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParamLitHint {
    Len,
    Prefix,
    Suffix,
    Generic,
}

#[derive(Debug, Clone)]
struct ReplaceableLitSite {
    occ_idx: usize,
    lit_src: String,
    candidate_types: &'static [&'static str],
    hint: ParamLitHint,
    byte_span: Option<(usize, usize)>,
}

fn expr_is_len_call(expr: &syn::Expr) -> bool {
    matches!(
        strip_parens_ref(expr),
        syn::Expr::MethodCall(mc) if mc.method == "len" && mc.args.is_empty()
    )
}

fn collect_replaceable_lit_sites_block(
    fn_src: &str,
    block: &syn::Block,
    out: &mut Vec<ReplaceableLitSite>,
) {
    for stmt in &block.stmts {
        if out.len() >= MAX_PARAM_SYNTH_LITERALS {
            return;
        }
        match stmt {
            syn::Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    collect_replaceable_lit_sites_expr(
                        fn_src,
                        &init.expr,
                        ParamLitHint::Generic,
                        out,
                    );
                    if let Some((_, div)) = &init.diverge {
                        collect_replaceable_lit_sites_expr(fn_src, div, ParamLitHint::Generic, out);
                    }
                }
            }
            syn::Stmt::Expr(expr, _) => {
                collect_replaceable_lit_sites_expr(fn_src, expr, ParamLitHint::Generic, out);
            }
            _ => {}
        }
    }
}

fn collect_replaceable_lit_sites_expr(
    fn_src: &str,
    expr: &syn::Expr,
    hint: ParamLitHint,
    out: &mut Vec<ReplaceableLitSite>,
) {
    if out.len() >= MAX_PARAM_SYNTH_LITERALS {
        return;
    }
    match expr {
        syn::Expr::Lit(el) => {
            let candidate_types: &'static [&'static str] = match &el.lit {
                syn::Lit::Int(li) => match li.suffix() {
                    "" => &["usize", "u32", "u64"],
                    "usize" => &["usize"],
                    "u32" => &["u32"],
                    "u64" => &["u64"],
                    _ => return,
                },
                syn::Lit::Str(_) => &["&str"],
                _ => return,
            };
            let occ_idx = out.len();
            let lit_src = el.lit.to_token_stream().to_string();
            let byte_span = token_stream_byte_span(fn_src, el.to_token_stream());
            out.push(ReplaceableLitSite {
                occ_idx,
                lit_src,
                candidate_types,
                hint,
                byte_span,
            });
        }
        syn::Expr::Unary(u) => {
            if matches!(u.op, syn::UnOp::Neg(_)) && matches!(u.expr.as_ref(), syn::Expr::Lit(_)) {
                return;
            }
            collect_replaceable_lit_sites_expr(fn_src, &u.expr, ParamLitHint::Generic, out);
        }
        syn::Expr::Paren(p) => collect_replaceable_lit_sites_expr(fn_src, &p.expr, hint, out),
        syn::Expr::Group(g) => collect_replaceable_lit_sites_expr(fn_src, &g.expr, hint, out),
        syn::Expr::Reference(r) => {
            collect_replaceable_lit_sites_expr(fn_src, &r.expr, hint, out);
        }
        syn::Expr::Cast(c) => {
            collect_replaceable_lit_sites_expr(fn_src, &c.expr, ParamLitHint::Generic, out);
        }
        syn::Expr::Try(t) => {
            collect_replaceable_lit_sites_expr(fn_src, &t.expr, ParamLitHint::Generic, out);
        }
        syn::Expr::Field(f) => {
            collect_replaceable_lit_sites_expr(fn_src, &f.base, ParamLitHint::Generic, out);
        }
        syn::Expr::Let(l) => {
            collect_replaceable_lit_sites_expr(fn_src, &l.expr, ParamLitHint::Generic, out);
        }
        syn::Expr::Return(r) => {
            if let Some(e) = &r.expr {
                collect_replaceable_lit_sites_expr(fn_src, e, ParamLitHint::Generic, out);
            }
        }
        syn::Expr::Binary(b) => {
            let left_hint = if expr_is_len_call(&b.right) {
                ParamLitHint::Len
            } else {
                ParamLitHint::Generic
            };
            let right_hint = if expr_is_len_call(&b.left) {
                ParamLitHint::Len
            } else {
                ParamLitHint::Generic
            };
            collect_replaceable_lit_sites_expr(fn_src, &b.left, left_hint, out);
            collect_replaceable_lit_sites_expr(fn_src, &b.right, right_hint, out);
        }
        syn::Expr::Call(c) => {
            collect_replaceable_lit_sites_expr(fn_src, &c.func, ParamLitHint::Generic, out);
            for arg in &c.args {
                collect_replaceable_lit_sites_expr(fn_src, arg, ParamLitHint::Generic, out);
            }
        }
        syn::Expr::MethodCall(mc) => {
            collect_replaceable_lit_sites_expr(fn_src, &mc.receiver, ParamLitHint::Generic, out);
            let arg_hint = if mc.method == "strip_prefix" || mc.method == "starts_with" {
                ParamLitHint::Prefix
            } else if mc.method == "strip_suffix" || mc.method == "ends_with" {
                ParamLitHint::Suffix
            } else {
                ParamLitHint::Generic
            };
            for arg in &mc.args {
                collect_replaceable_lit_sites_expr(fn_src, arg, arg_hint, out);
            }
        }
        syn::Expr::Closure(cl) => {
            collect_replaceable_lit_sites_expr(fn_src, &cl.body, ParamLitHint::Generic, out);
        }
        syn::Expr::Block(eb) => collect_replaceable_lit_sites_block(fn_src, &eb.block, out),
        syn::Expr::If(ei) => {
            collect_replaceable_lit_sites_expr(fn_src, &ei.cond, ParamLitHint::Generic, out);
            collect_replaceable_lit_sites_block(fn_src, &ei.then_branch, out);
            if let Some((_, els)) = &ei.else_branch {
                collect_replaceable_lit_sites_expr(fn_src, els, ParamLitHint::Generic, out);
            }
        }
        syn::Expr::Match(em) => {
            collect_replaceable_lit_sites_expr(fn_src, &em.expr, ParamLitHint::Generic, out);
            for arm in &em.arms {
                if let Some((_, g)) = &arm.guard {
                    collect_replaceable_lit_sites_expr(fn_src, g, ParamLitHint::Generic, out);
                }
                collect_replaceable_lit_sites_expr(fn_src, &arm.body, ParamLitHint::Generic, out);
            }
        }
        syn::Expr::ForLoop(fl) => {
            collect_replaceable_lit_sites_expr(fn_src, &fl.expr, ParamLitHint::Generic, out);
            collect_replaceable_lit_sites_block(fn_src, &fl.body, out);
        }
        syn::Expr::Range(r) => {
            if let Some(s) = &r.start {
                collect_replaceable_lit_sites_expr(fn_src, s, ParamLitHint::Generic, out);
            }
            if let Some(e) = &r.end {
                collect_replaceable_lit_sites_expr(fn_src, e, ParamLitHint::Generic, out);
            }
        }
        syn::Expr::Tuple(t) => {
            for elem in &t.elems {
                collect_replaceable_lit_sites_expr(fn_src, elem, ParamLitHint::Generic, out);
            }
        }
        syn::Expr::Array(a) => {
            for elem in &a.elems {
                collect_replaceable_lit_sites_expr(fn_src, elem, ParamLitHint::Generic, out);
            }
        }
        syn::Expr::Index(ix) => {
            collect_replaceable_lit_sites_expr(fn_src, &ix.expr, ParamLitHint::Generic, out);
            collect_replaceable_lit_sites_expr(fn_src, &ix.index, ParamLitHint::Generic, out);
        }
        _ => {}
    }
}

fn replace_nth_replaceable_lit_block(
    block: &mut syn::Block,
    target_occ: usize,
    counter: &mut usize,
    param_ident: &str,
) -> bool {
    for stmt in &mut block.stmts {
        if *counter > target_occ {
            return true;
        }
        match stmt {
            syn::Stmt::Local(local) => {
                if let Some(init) = &mut local.init {
                    if replace_nth_replaceable_lit_expr(
                        &mut init.expr,
                        target_occ,
                        counter,
                        param_ident,
                    ) {
                        return true;
                    }
                    if let Some((_, div)) = &mut init.diverge
                        && replace_nth_replaceable_lit_expr(div, target_occ, counter, param_ident)
                    {
                        return true;
                    }
                }
            }
            syn::Stmt::Expr(expr, _) => {
                let replaced =
                    replace_nth_replaceable_lit_expr(expr, target_occ, counter, param_ident);
                if replaced {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn replace_nth_replaceable_lit_expr(
    expr: &mut syn::Expr,
    target_occ: usize,
    counter: &mut usize,
    param_ident: &str,
) -> bool {
    if *counter > target_occ {
        return true;
    }
    match expr {
        syn::Expr::Lit(el) => {
            let replaceable = match &el.lit {
                syn::Lit::Int(li) => matches!(li.suffix(), "" | "usize" | "u32" | "u64"),
                syn::Lit::Str(_) => true,
                _ => false,
            };
            if !replaceable {
                return false;
            }
            let cur = *counter;
            *counter += 1;
            if cur == target_occ
                && let Ok(parsed) = syn::parse_str::<syn::Expr>(param_ident)
            {
                *expr = parsed;
                return true;
            }
            false
        }
        syn::Expr::Unary(u) => {
            if matches!(u.op, syn::UnOp::Neg(_)) && matches!(u.expr.as_ref(), syn::Expr::Lit(_)) {
                return false;
            }
            replace_nth_replaceable_lit_expr(&mut u.expr, target_occ, counter, param_ident)
        }
        syn::Expr::Paren(p) => {
            replace_nth_replaceable_lit_expr(&mut p.expr, target_occ, counter, param_ident)
        }
        syn::Expr::Group(g) => {
            replace_nth_replaceable_lit_expr(&mut g.expr, target_occ, counter, param_ident)
        }
        syn::Expr::Reference(r) => {
            replace_nth_replaceable_lit_expr(&mut r.expr, target_occ, counter, param_ident)
        }
        syn::Expr::Cast(c) => {
            replace_nth_replaceable_lit_expr(&mut c.expr, target_occ, counter, param_ident)
        }
        syn::Expr::Try(t) => {
            replace_nth_replaceable_lit_expr(&mut t.expr, target_occ, counter, param_ident)
        }
        syn::Expr::Field(f) => {
            replace_nth_replaceable_lit_expr(&mut f.base, target_occ, counter, param_ident)
        }
        syn::Expr::Let(l) => {
            replace_nth_replaceable_lit_expr(&mut l.expr, target_occ, counter, param_ident)
        }
        syn::Expr::Return(r) => r
            .expr
            .as_deref_mut()
            .is_some_and(|e| replace_nth_replaceable_lit_expr(e, target_occ, counter, param_ident)),
        syn::Expr::Binary(b) => {
            replace_nth_replaceable_lit_expr(&mut b.left, target_occ, counter, param_ident)
                || replace_nth_replaceable_lit_expr(&mut b.right, target_occ, counter, param_ident)
        }
        syn::Expr::Call(c) => {
            if replace_nth_replaceable_lit_expr(&mut c.func, target_occ, counter, param_ident) {
                return true;
            }
            for arg in &mut c.args {
                if replace_nth_replaceable_lit_expr(arg, target_occ, counter, param_ident) {
                    return true;
                }
            }
            false
        }
        syn::Expr::MethodCall(mc) => {
            if replace_nth_replaceable_lit_expr(&mut mc.receiver, target_occ, counter, param_ident)
            {
                return true;
            }
            for arg in &mut mc.args {
                if replace_nth_replaceable_lit_expr(arg, target_occ, counter, param_ident) {
                    return true;
                }
            }
            false
        }
        syn::Expr::Closure(cl) => {
            replace_nth_replaceable_lit_expr(&mut cl.body, target_occ, counter, param_ident)
        }
        syn::Expr::Block(eb) => {
            replace_nth_replaceable_lit_block(&mut eb.block, target_occ, counter, param_ident)
        }
        syn::Expr::If(ei) => {
            replace_nth_replaceable_lit_expr(&mut ei.cond, target_occ, counter, param_ident)
                || replace_nth_replaceable_lit_block(
                    &mut ei.then_branch,
                    target_occ,
                    counter,
                    param_ident,
                )
                || ei.else_branch.as_mut().is_some_and(|(_, els)| {
                    replace_nth_replaceable_lit_expr(els, target_occ, counter, param_ident)
                })
        }
        syn::Expr::Match(em) => {
            if replace_nth_replaceable_lit_expr(&mut em.expr, target_occ, counter, param_ident) {
                return true;
            }
            for arm in &mut em.arms {
                if let Some((_, g)) = &mut arm.guard
                    && replace_nth_replaceable_lit_expr(g, target_occ, counter, param_ident)
                {
                    return true;
                }
                if replace_nth_replaceable_lit_expr(&mut arm.body, target_occ, counter, param_ident)
                {
                    return true;
                }
            }
            false
        }
        syn::Expr::ForLoop(fl) => {
            replace_nth_replaceable_lit_expr(&mut fl.expr, target_occ, counter, param_ident)
                || replace_nth_replaceable_lit_block(&mut fl.body, target_occ, counter, param_ident)
        }
        syn::Expr::Range(r) => {
            r.start.as_deref_mut().is_some_and(|s| {
                replace_nth_replaceable_lit_expr(s, target_occ, counter, param_ident)
            }) || r.end.as_deref_mut().is_some_and(|e| {
                replace_nth_replaceable_lit_expr(e, target_occ, counter, param_ident)
            })
        }
        syn::Expr::Tuple(t) => {
            for elem in &mut t.elems {
                if replace_nth_replaceable_lit_expr(elem, target_occ, counter, param_ident) {
                    return true;
                }
            }
            false
        }
        syn::Expr::Array(a) => {
            for elem in &mut a.elems {
                if replace_nth_replaceable_lit_expr(elem, target_occ, counter, param_ident) {
                    return true;
                }
            }
            false
        }
        syn::Expr::Index(ix) => {
            replace_nth_replaceable_lit_expr(&mut ix.expr, target_occ, counter, param_ident)
                || replace_nth_replaceable_lit_expr(&mut ix.index, target_occ, counter, param_ident)
        }
        _ => false,
    }
}

fn common_name_stem(names: &[&str]) -> String {
    let split: Vec<Vec<&str>> = names
        .iter()
        .map(|n| n.split('_').filter(|s| !s.is_empty()).collect())
        .collect();
    let Some(first) = split.first() else {
        return "shared".to_owned();
    };
    let min_len = split.iter().map(Vec::len).min().unwrap_or(0);

    let mut prefix_len = 0usize;
    while prefix_len < min_len
        && split
            .iter()
            .all(|parts| parts[prefix_len] == first[prefix_len])
    {
        prefix_len += 1;
    }

    let mut suffix_len = 0usize;
    while suffix_len + prefix_len < min_len
        && split
            .iter()
            .all(|parts| parts[parts.len() - 1 - suffix_len] == first[first.len() - 1 - suffix_len])
    {
        suffix_len += 1;
    }

    let mut tokens: Vec<&str> = Vec::with_capacity(prefix_len + suffix_len);
    tokens.extend_from_slice(&first[..prefix_len]);
    if suffix_len > 0 {
        tokens.extend_from_slice(&first[first.len() - suffix_len..]);
    }
    let stem = tokens.join("_");
    if stem.is_empty() || matches!(stem.as_str(), "is" | "to" | "as" | "in" | "of") {
        "shared".to_owned()
    } else {
        stem
    }
}

fn choose_fresh_param_name(proto_ast: &syn::ItemFn, preferred: &str) -> String {
    choose_fresh_param_name_excluding(proto_ast, preferred, &[])
}

fn choose_fresh_param_name_excluding(
    proto_ast: &syn::ItemFn,
    preferred: &str,
    extra_reserved: &[&str],
) -> String {
    let mut used = BTreeSet::new();
    if let Some(params) = extract_simple_param_names(proto_ast) {
        used.extend(params);
    }
    collect_stream_idents(proto_ast.block.to_token_stream(), &mut used);
    for &r in extra_reserved {
        used.insert(r.to_owned());
    }
    if !used.contains(preferred) {
        return preferred.to_owned();
    }
    let mut suffix = 2usize;
    loop {
        let cand = format!("{preferred}_{suffix}");
        if !used.contains(&cand) {
            return cand;
        }
        suffix += 1;
    }
}

fn choose_synthesized_base_name(
    names: &[&str],
    param_ty: &str,
    hint: ParamLitHint,
    used_names: &BTreeSet<String>,
) -> (String, &'static str) {
    let stem = common_name_stem(names);
    let (suffix, preferred_param) = match (param_ty, hint) {
        ("&str", ParamLitHint::Prefix) => ("_with_prefix", "prefix"),
        ("&str", ParamLitHint::Suffix) => ("_with_suffix", "suffix"),
        ("&str", _) => ("_with_str", "expected"),
        ("usize", _) | (_, ParamLitHint::Len) => ("_with_len", "expected_len"),
        _ => ("_with_param", "expected"),
    };
    let base = format!("{stem}{suffix}");
    let mut clean = sanitize_lean_ident(&base);
    if clean.starts_with("v_") && !base.starts_with("v_") {
        clean = base;
    }
    if !used_names.contains(&clean) {
        return (clean, preferred_param);
    }
    let mut idx = 2usize;
    loop {
        let cand = format!("{clean}_{idx}");
        if !used_names.contains(&cand) {
            return (cand, preferred_param);
        }
        idx += 1;
    }
}

fn render_synthesized_base_fn(
    proto_src: &str,
    site: &ReplaceableLitSite,
    base_name: &str,
    param_name: &str,
    param_ty: &str,
) -> Option<(syn::ItemFn, String)> {
    let parsed: syn::ItemFn = syn::parse_str(proto_src).ok()?;

    // Attempt byte-exact rewrite on `proto_src` to preserve readable formatting.
    if let Some((lit_start, lit_end)) = site.byte_span
        && let Some(ident_start) =
            line_col_to_byte_offset(proto_src, parsed.sig.ident.span().start())
        && let Some(ident_end) = line_col_to_byte_offset(proto_src, parsed.sig.ident.span().end())
        && let Some(close_paren) =
            line_col_to_byte_offset(proto_src, parsed.sig.paren_token.span.close().start())
        && ident_end <= close_paren
        && close_paren < lit_start
        && lit_end <= proto_src.len()
    {
        let param_insert = if parsed.sig.inputs.is_empty() {
            format!("{param_name}: {param_ty}")
        } else if parsed.sig.inputs.trailing_punct() {
            format!(" {param_name}: {param_ty}")
        } else {
            format!(", {param_name}: {param_ty}")
        };
        let mut rendered = proto_src.to_owned();
        rendered.replace_range(lit_start..lit_end, param_name);
        rendered.replace_range(close_paren..close_paren, &param_insert);
        rendered.replace_range(ident_start..ident_end, base_name);
        if let Ok(reparsed) = syn::parse_str::<syn::ItemFn>(&rendered) {
            return Some((reparsed, rendered));
        }
    }

    // Fallback: AST rewrite + token rendering.
    let mut cloned = parsed;
    cloned.attrs.clear();
    cloned.vis = syn::parse_str::<syn::Visibility>("pub").ok()?;
    cloned.sig.ident = syn::Ident::new(base_name, proc_macro2::Span::call_site());
    let extra_arg: syn::FnArg = syn::parse_str(&format!("{param_name}: {param_ty}")).ok()?;
    cloned.sig.inputs.push(extra_arg);
    let mut counter = 0usize;
    if !replace_nth_replaceable_lit_block(&mut cloned.block, site.occ_idx, &mut counter, param_name)
    {
        return None;
    }
    let rendered = format_canonical_fn(&cloned)?;
    let reparsed: syn::ItemFn = syn::parse_str(&rendered).ok()?;
    Some((reparsed, rendered))
}

#[derive(Clone)]
struct ParamSynthMember {
    entry_idx: usize,
    class_idx: usize,
    site: ReplaceableLitSite,
}

type ParamSynthKey = (String, String, &'static str, String);

struct ParamSynthContext<'a> {
    repo: &'a str,
    classes: &'a mut [ConsolidationClass],
    class_metas: &'a [PlannedClassMeta],
    entries: &'a mut Vec<SharedFnEntry>,
    current_helpers: &'a mut BTreeMap<String, syn::ItemFn>,
    seen_names: &'a mut BTreeSet<String>,
    call_edges: &'a mut BTreeMap<String, BTreeSet<String>>,
    synthesized_bases: &'a mut Vec<SynthesizedBaseHelper>,
}

fn synthesize_param_bases_for_repo(ctx: &mut ParamSynthContext<'_>) {
    let empty_ctx = LeanSynthesisContext::default();
    let mut grouped: BTreeMap<ParamSynthKey, Vec<ParamSynthMember>> = BTreeMap::new();

    for (entry_idx, entry) in ctx.entries.iter().enumerate() {
        let Some(class_idx) = entry.class_idx else {
            continue;
        };
        let cls = &ctx.classes[class_idx];
        if cls.reused_existing || cls.external_crate_name.is_some() || cls.factored_from.is_some() {
            continue;
        }
        let unfactored_src = &cls.canonical_fn_src;
        let Ok(parsed_src) = syn::parse_str::<syn::ItemFn>(unfactored_src) else {
            continue;
        };
        let mut sites = Vec::new();
        collect_replaceable_lit_sites_block(unfactored_src, &parsed_src.block, &mut sites);
        if sites.is_empty() {
            continue;
        }

        let placeholder = choose_fresh_param_name(&parsed_src, "__vein_hole");
        for site in sites {
            for &param_ty in site.candidate_types {
                let mut cand = parsed_src.clone();
                let Ok(extra_arg) =
                    syn::parse_str::<syn::FnArg>(&format!("{placeholder}: {param_ty}"))
                else {
                    continue;
                };
                cand.sig.inputs.push(extra_arg);
                let mut counter = 0usize;
                if !replace_nth_replaceable_lit_block(
                    &mut cand.block,
                    site.occ_idx,
                    &mut counter,
                    &placeholder,
                ) {
                    continue;
                }
                let Some(self_proof) = synthesize_lean_equiv_theorem_with_context(
                    &cand, &cand, &empty_ctx, &empty_ctx,
                ) else {
                    continue;
                };
                if check_lean_proof_soundness_tokens(&self_proof).is_err() {
                    continue;
                }
                let Some(template_hash) = algo_hash_for_standalone_fn(&cand) else {
                    continue;
                };
                let Some(template_sig_key) = extract_lean_sig_key(&cand) else {
                    continue;
                };
                let key = (
                    cls.signature_key.clone(),
                    template_sig_key,
                    param_ty,
                    template_hash,
                );
                let bucket = grouped.entry(key).or_default();
                if !bucket.iter().any(|m| m.class_idx == class_idx) {
                    bucket.push(ParamSynthMember {
                        entry_idx,
                        class_idx,
                        site: site.clone(),
                    });
                }
                // Found the first type-checked primitive type for this literal site.
                break;
            }
        }
    }

    let mut candidates: Vec<(ParamSynthKey, Vec<ParamSynthMember>)> = grouped
        .into_iter()
        .filter(|(_, members)| members.len() >= 2)
        .collect();
    candidates.sort_by(|(ka, ma), (kb, mb)| {
        (std::cmp::Reverse(ma.len()), ka).cmp(&(std::cmp::Reverse(mb.len()), kb))
    });

    for ((_orig_sig, template_sig_key, param_ty, template_hash), members) in candidates {
        let active: Vec<ParamSynthMember> = members
            .into_iter()
            .filter(|m| ctx.classes[m.class_idx].factored_from.is_none())
            .collect();
        if active.len() < 2 {
            continue;
        }
        let distinct_lits: BTreeSet<&str> =
            active.iter().map(|m| m.site.lit_src.as_str()).collect();
        if distinct_lits.len() < 2 {
            continue;
        }
        let Some((template_param_types, template_ret_type)) = parse_sig_key(&template_sig_key)
        else {
            continue;
        };

        // Skip synthesizing a duplicate base helper if an equivalent helper already exists
        // in `entries` (subsequent `try_literal_specialization` will factor onto it).
        let already_has_base = ctx.entries.iter().any(|e| {
            e.algo_hash == template_hash
                && e.param_types == template_param_types
                && e.ret_type == template_ret_type
        });
        if already_has_base {
            continue;
        }

        // Deterministic prototype choice: shortest unfactored source, then canonical name.
        let Some(proto_member) = active.iter().min_by_key(|m| {
            let cls = &ctx.classes[m.class_idx];
            (cls.canonical_fn_src.len(), cls.canonical_name.as_str())
        }) else {
            continue;
        };
        let proto_src = ctx.classes[proto_member.class_idx].canonical_fn_src.clone();
        let Ok(proto_parsed) = syn::parse_str::<syn::ItemFn>(&proto_src) else {
            continue;
        };
        let mut group_names: Vec<&str> = active
            .iter()
            .map(|m| ctx.classes[m.class_idx].canonical_name.as_str())
            .collect();
        group_names.sort_unstable();
        let (base_name, preferred_param) = choose_synthesized_base_name(
            &group_names,
            param_ty,
            proto_member.site.hint,
            ctx.seen_names,
        );
        let param_name = choose_fresh_param_name(&proto_parsed, preferred_param);

        let Some((base_ast, base_fn_src)) = render_synthesized_base_fn(
            &proto_src,
            &proto_member.site,
            &base_name,
            &param_name,
            param_ty,
        ) else {
            continue;
        };
        let Some(base_param_names) = extract_simple_param_names(&base_ast) else {
            continue;
        };
        let base_ir_nodes =
            lower_item_fn(&base_ast).map_or(base_fn_src.len(), |ir| ir.node_count());
        let base_entry = SharedFnEntry {
            name: base_name.clone(),
            param_names: base_param_names,
            param_types: template_param_types,
            ret_type: template_ret_type,
            algo_hash: template_hash,
            ir_node_count: base_ir_nodes,
            unfactored_ast: base_ast.clone(),
            egraph_self_contained: true,
            class_idx: None,
        };

        let mut trial_helpers = ctx.current_helpers.clone();
        trial_helpers.insert(base_name.clone(), base_ast.clone());

        // Verify BOTH `algo_equiv` AND `lean_proof` (+ soundness guard) for every member of
        // every rewritten class in this group. Fail closed if any proof fails to synthesize.
        let mut verified_rewrites: Vec<(usize, String, syn::ItemFn, String, Vec<String>)> =
            Vec::with_capacity(active.len());
        let mut all_verified = true;
        for m in &active {
            let entry = &ctx.entries[m.entry_idx];
            let unfactored_src = ctx.classes[m.class_idx].canonical_fn_src.clone();
            let mut args = entry.param_names.clone();
            args.push(m.site.lit_src.clone());
            let call_expr = format!("{base_name}({})", args.join(", "));
            let Some((factored_ast, factored_src)) =
                replace_fn_body_src(&unfactored_src, &call_expr)
            else {
                all_verified = false;
                break;
            };
            let verify_input = FactorVerifyInput {
                fn_name: &entry.name,
                unfactored_ast: &entry.unfactored_ast,
                member_asts: &ctx.class_metas[m.class_idx].member_asts,
                current_helpers: &trial_helpers,
                call_edges: ctx.call_edges,
                pre_verified_egraph: false,
            };
            let Some(new_member_proofs) =
                verify_factored_candidate(&verify_input, &base_entry, &factored_ast)
            else {
                all_verified = false;
                break;
            };
            verified_rewrites.push((
                m.class_idx,
                unfactored_src,
                factored_ast,
                factored_src,
                new_member_proofs,
            ));
        }

        if !all_verified || verified_rewrites.len() < 2 {
            continue;
        }

        // Commit the synthesized base helper and all verified class rewrites.
        ctx.seen_names.insert(base_name.clone());
        ctx.current_helpers.insert(base_name.clone(), base_ast);
        ctx.entries.push(base_entry);
        ctx.synthesized_bases.push(SynthesizedBaseHelper {
            repo: ctx.repo.to_owned(),
            name: base_name.clone(),
            fn_src: base_fn_src,
            signature_key: template_sig_key,
        });

        for (class_idx, unfactored_src, factored_ast, factored_src, new_member_proofs) in
            verified_rewrites
        {
            let cls = &mut ctx.classes[class_idx];
            cls.unfactored_fn_src = Some(unfactored_src);
            cls.canonical_fn_src = factored_src;
            cls.factored_from = Some(base_name.clone());
            for (member, proof) in cls.members.iter_mut().zip(new_member_proofs) {
                member.lean_proof = proof;
            }
            ctx.current_helpers
                .insert(cls.canonical_name.clone(), factored_ast);
            ctx.call_edges
                .entry(cls.canonical_name.clone())
                .or_default()
                .insert(base_name.clone());
        }
    }

    // Second pass: 2-hole `(prefix: &str, expected_len: usize)` base synthesis for
    // remaining unfactored classes differing in BOTH a `strip_prefix`/`starts_with` literal
    // AND a `.len()` integer literal.
    synthesize_two_hole_prefix_len_bases_for_repo(ctx);
}

fn choose_synthesized_two_hole_base_name(names: &[&str], used_names: &BTreeSet<String>) -> String {
    let stem = common_name_stem(names);
    let base = format!("{stem}_with_prefix_and_len");
    let mut clean = sanitize_lean_ident(&base);
    if clean.starts_with("v_") && !base.starts_with("v_") {
        clean = base;
    }
    if !used_names.contains(&clean) {
        return clean;
    }
    let mut idx = 2usize;
    loop {
        let cand = format!("{clean}_{idx}");
        if !used_names.contains(&cand) {
            return cand;
        }
        idx += 1;
    }
}

fn replace_two_replaceable_lits_block(
    block: &mut syn::Block,
    first_occ: usize,
    first_ident: &str,
    second_occ: usize,
    second_ident: &str,
) -> bool {
    if first_occ == second_occ {
        return false;
    }
    // Replace the higher occurrence index first so the lower occurrence index stays unchanged.
    let ((hi_occ, hi_ident), (lo_occ, lo_ident)) = if first_occ > second_occ {
        ((first_occ, first_ident), (second_occ, second_ident))
    } else {
        ((second_occ, second_ident), (first_occ, first_ident))
    };
    let mut c1 = 0usize;
    if !replace_nth_replaceable_lit_block(block, hi_occ, &mut c1, hi_ident) {
        return false;
    }
    let mut c2 = 0usize;
    replace_nth_replaceable_lit_block(block, lo_occ, &mut c2, lo_ident)
}

fn render_synthesized_two_hole_base_fn(
    proto_src: &str,
    prefix_site: &ReplaceableLitSite,
    len_site: &ReplaceableLitSite,
    base_name: &str,
    prefix_param: &str,
    len_param: &str,
) -> Option<(syn::ItemFn, String)> {
    let parsed: syn::ItemFn = syn::parse_str(proto_src).ok()?;

    // Attempt byte-exact rewrite on `proto_src` to preserve readable formatting.
    if let Some((pfx_start, pfx_end)) = prefix_site.byte_span
        && let Some((len_start, len_end)) = len_site.byte_span
        && let Some(ident_start) =
            line_col_to_byte_offset(proto_src, parsed.sig.ident.span().start())
        && let Some(ident_end) = line_col_to_byte_offset(proto_src, parsed.sig.ident.span().end())
        && let Some(close_paren) =
            line_col_to_byte_offset(proto_src, parsed.sig.paren_token.span.close().start())
        && ident_end <= close_paren
        && close_paren < pfx_start
        && close_paren < len_start
        && pfx_end <= proto_src.len()
        && len_end <= proto_src.len()
        && (pfx_end <= len_start || len_end <= pfx_start)
    {
        let param_insert = if parsed.sig.inputs.is_empty() {
            format!("{prefix_param}: &str, {len_param}: usize")
        } else if parsed.sig.inputs.trailing_punct() {
            format!(" {prefix_param}: &str, {len_param}: usize")
        } else {
            format!(", {prefix_param}: &str, {len_param}: usize")
        };
        let mut edits = vec![
            (pfx_start, pfx_end, prefix_param.to_owned()),
            (len_start, len_end, len_param.to_owned()),
            (close_paren, close_paren, param_insert),
            (ident_start, ident_end, base_name.to_owned()),
        ];
        edits.sort_by_key(|e| std::cmp::Reverse((e.0, e.1)));
        let mut rendered = proto_src.to_owned();
        let mut prev_start = usize::MAX;
        let mut non_overlapping = true;
        for (start, end, repl) in edits {
            if end > prev_start {
                non_overlapping = false;
                break;
            }
            rendered.replace_range(start..end, &repl);
            prev_start = start;
        }
        if non_overlapping && let Ok(reparsed) = syn::parse_str::<syn::ItemFn>(&rendered) {
            return Some((reparsed, rendered));
        }
    }

    // Fallback: AST rewrite + token rendering.
    let mut cloned = parsed;
    cloned.attrs.clear();
    cloned.vis = syn::parse_str::<syn::Visibility>("pub").ok()?;
    cloned.sig.ident = syn::Ident::new(base_name, proc_macro2::Span::call_site());
    let pfx_arg: syn::FnArg = syn::parse_str(&format!("{prefix_param}: &str")).ok()?;
    let len_arg: syn::FnArg = syn::parse_str(&format!("{len_param}: usize")).ok()?;
    cloned.sig.inputs.push(pfx_arg);
    cloned.sig.inputs.push(len_arg);
    if !replace_two_replaceable_lits_block(
        &mut cloned.block,
        prefix_site.occ_idx,
        prefix_param,
        len_site.occ_idx,
        len_param,
    ) {
        return None;
    }
    let rendered = format_canonical_fn(&cloned)?;
    let reparsed: syn::ItemFn = syn::parse_str(&rendered).ok()?;
    Some((reparsed, rendered))
}

#[derive(Clone)]
struct TwoHoleSynthMember {
    entry_idx: usize,
    class_idx: usize,
    prefix_site: ReplaceableLitSite,
    len_site: ReplaceableLitSite,
}

type TwoHoleSynthKey = (String, String, String);

fn synthesize_two_hole_prefix_len_bases_for_repo(ctx: &mut ParamSynthContext<'_>) {
    let empty_ctx = LeanSynthesisContext::default();
    let mut grouped: BTreeMap<TwoHoleSynthKey, Vec<TwoHoleSynthMember>> = BTreeMap::new();

    for (entry_idx, entry) in ctx.entries.iter().enumerate() {
        let Some(class_idx) = entry.class_idx else {
            continue;
        };
        let cls = &ctx.classes[class_idx];
        if cls.reused_existing || cls.external_crate_name.is_some() || cls.factored_from.is_some() {
            continue;
        }
        let unfactored_src = &cls.canonical_fn_src;
        let Ok(parsed_src) = syn::parse_str::<syn::ItemFn>(unfactored_src) else {
            continue;
        };
        let mut sites = Vec::new();
        collect_replaceable_lit_sites_block(unfactored_src, &parsed_src.block, &mut sites);
        let prefix_sites: Vec<&ReplaceableLitSite> = sites
            .iter()
            .filter(|s| s.hint == ParamLitHint::Prefix && s.candidate_types.contains(&"&str"))
            .collect();
        let len_sites: Vec<&ReplaceableLitSite> = sites
            .iter()
            .filter(|s| s.hint == ParamLitHint::Len && s.candidate_types.contains(&"usize"))
            .collect();
        if prefix_sites.is_empty() || len_sites.is_empty() {
            continue;
        }

        let pfx_ph = choose_fresh_param_name(&parsed_src, "__vein_hole_prefix");
        let len_ph = choose_fresh_param_name_excluding(&parsed_src, "__vein_hole_len", &[&pfx_ph]);

        for ps in &prefix_sites {
            for ls in &len_sites {
                if ps.occ_idx == ls.occ_idx {
                    continue;
                }
                let mut cand = parsed_src.clone();
                let Ok(pfx_arg) = syn::parse_str::<syn::FnArg>(&format!("{pfx_ph}: &str")) else {
                    continue;
                };
                let Ok(len_arg) = syn::parse_str::<syn::FnArg>(&format!("{len_ph}: usize")) else {
                    continue;
                };
                cand.sig.inputs.push(pfx_arg);
                cand.sig.inputs.push(len_arg);
                if !replace_two_replaceable_lits_block(
                    &mut cand.block,
                    ps.occ_idx,
                    &pfx_ph,
                    ls.occ_idx,
                    &len_ph,
                ) {
                    continue;
                }
                let Some(self_proof) = synthesize_lean_equiv_theorem_with_context(
                    &cand, &cand, &empty_ctx, &empty_ctx,
                ) else {
                    continue;
                };
                if check_lean_proof_soundness_tokens(&self_proof).is_err() {
                    continue;
                }
                let Some(template_hash) = algo_hash_for_standalone_fn(&cand) else {
                    continue;
                };
                let Some(template_sig_key) = extract_lean_sig_key(&cand) else {
                    continue;
                };
                let key = (cls.signature_key.clone(), template_sig_key, template_hash);
                let bucket = grouped.entry(key).or_default();
                if !bucket.iter().any(|m| m.class_idx == class_idx) {
                    bucket.push(TwoHoleSynthMember {
                        entry_idx,
                        class_idx,
                        prefix_site: (*ps).clone(),
                        len_site: (*ls).clone(),
                    });
                }
            }
        }
    }

    let mut candidates: Vec<(TwoHoleSynthKey, Vec<TwoHoleSynthMember>)> = grouped
        .into_iter()
        .filter(|(_, members)| members.len() >= 2)
        .collect();
    candidates.sort_by(|(ka, ma), (kb, mb)| {
        (std::cmp::Reverse(ma.len()), ka).cmp(&(std::cmp::Reverse(mb.len()), kb))
    });

    for ((_orig_sig, template_sig_key, template_hash), members) in candidates {
        let active: Vec<TwoHoleSynthMember> = members
            .into_iter()
            .filter(|m| ctx.classes[m.class_idx].factored_from.is_none())
            .collect();
        if active.len() < 2 {
            continue;
        }
        let distinct_prefixes: BTreeSet<&str> = active
            .iter()
            .map(|m| m.prefix_site.lit_src.as_str())
            .collect();
        let distinct_lens: BTreeSet<&str> =
            active.iter().map(|m| m.len_site.lit_src.as_str()).collect();
        if distinct_prefixes.len() < 2 || distinct_lens.len() < 2 {
            continue;
        }
        let Some((template_param_types, template_ret_type)) = parse_sig_key(&template_sig_key)
        else {
            continue;
        };

        let already_has_base = ctx.entries.iter().any(|e| {
            e.algo_hash == template_hash
                && e.param_types == template_param_types
                && e.ret_type == template_ret_type
        });
        if already_has_base {
            continue;
        }

        let Some(proto_member) = active.iter().min_by_key(|m| {
            let cls = &ctx.classes[m.class_idx];
            (cls.canonical_fn_src.len(), cls.canonical_name.as_str())
        }) else {
            continue;
        };
        let proto_src = ctx.classes[proto_member.class_idx].canonical_fn_src.clone();
        let Ok(proto_parsed) = syn::parse_str::<syn::ItemFn>(&proto_src) else {
            continue;
        };
        let mut group_names: Vec<&str> = active
            .iter()
            .map(|m| ctx.classes[m.class_idx].canonical_name.as_str())
            .collect();
        group_names.sort_unstable();
        let base_name = choose_synthesized_two_hole_base_name(&group_names, ctx.seen_names);
        let prefix_param = choose_fresh_param_name(&proto_parsed, "prefix");
        let len_param =
            choose_fresh_param_name_excluding(&proto_parsed, "expected_len", &[&prefix_param]);

        let Some((base_ast, base_fn_src)) = render_synthesized_two_hole_base_fn(
            &proto_src,
            &proto_member.prefix_site,
            &proto_member.len_site,
            &base_name,
            &prefix_param,
            &len_param,
        ) else {
            continue;
        };
        let Some(base_param_names) = extract_simple_param_names(&base_ast) else {
            continue;
        };
        let base_ir_nodes =
            lower_item_fn(&base_ast).map_or(base_fn_src.len(), |ir| ir.node_count());
        let base_entry = SharedFnEntry {
            name: base_name.clone(),
            param_names: base_param_names,
            param_types: template_param_types,
            ret_type: template_ret_type,
            algo_hash: template_hash,
            ir_node_count: base_ir_nodes,
            unfactored_ast: base_ast.clone(),
            egraph_self_contained: true,
            class_idx: None,
        };

        let mut trial_helpers = ctx.current_helpers.clone();
        trial_helpers.insert(base_name.clone(), base_ast.clone());

        let mut verified_rewrites: Vec<(usize, String, syn::ItemFn, String, Vec<String>)> =
            Vec::with_capacity(active.len());
        let mut all_verified = true;
        for m in &active {
            let entry = &ctx.entries[m.entry_idx];
            let unfactored_src = ctx.classes[m.class_idx].canonical_fn_src.clone();
            let mut args = entry.param_names.clone();
            args.push(m.prefix_site.lit_src.clone());
            args.push(m.len_site.lit_src.clone());
            let call_expr = format!("{base_name}({})", args.join(", "));
            let Some((factored_ast, factored_src)) =
                replace_fn_body_src(&unfactored_src, &call_expr)
            else {
                all_verified = false;
                break;
            };
            let verify_input = FactorVerifyInput {
                fn_name: &entry.name,
                unfactored_ast: &entry.unfactored_ast,
                member_asts: &ctx.class_metas[m.class_idx].member_asts,
                current_helpers: &trial_helpers,
                call_edges: ctx.call_edges,
                pre_verified_egraph: false,
            };
            let Some(new_member_proofs) =
                verify_factored_candidate(&verify_input, &base_entry, &factored_ast)
            else {
                all_verified = false;
                break;
            };
            verified_rewrites.push((
                m.class_idx,
                unfactored_src,
                factored_ast,
                factored_src,
                new_member_proofs,
            ));
        }

        if !all_verified || verified_rewrites.len() < 2 {
            continue;
        }

        ctx.seen_names.insert(base_name.clone());
        ctx.current_helpers.insert(base_name.clone(), base_ast);
        ctx.entries.push(base_entry);
        ctx.synthesized_bases.push(SynthesizedBaseHelper {
            repo: ctx.repo.to_owned(),
            name: base_name.clone(),
            fn_src: base_fn_src,
            signature_key: template_sig_key,
        });

        for (class_idx, unfactored_src, factored_ast, factored_src, new_member_proofs) in
            verified_rewrites
        {
            let cls = &mut ctx.classes[class_idx];
            cls.unfactored_fn_src = Some(unfactored_src);
            cls.canonical_fn_src = factored_src;
            cls.factored_from = Some(base_name.clone());
            for (member, proof) in cls.members.iter_mut().zip(new_member_proofs) {
                member.lean_proof = proof;
            }
            ctx.current_helpers
                .insert(cls.canonical_name.clone(), factored_ast);
            ctx.call_edges
                .entry(cls.canonical_name.clone())
                .or_default()
                .insert(base_name.clone());
        }
    }
}

fn factor_shared_crate_classes(
    classes: &mut [ConsolidationClass],
    class_metas: &[PlannedClassMeta],
    existing_shared_fns_by_repo: &BTreeMap<String, Vec<IndexedAlgoFn>>,
    synthesize_param_bases: bool,
    synthesized_bases: &mut Vec<SynthesizedBaseHelper>,
) {
    let mut class_indices_by_repo: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, cls) in classes.iter().enumerate() {
        if cls.external_crate_name.is_some() {
            continue;
        }
        class_indices_by_repo
            .entry(cls.repo.clone())
            .or_default()
            .push(idx);
    }

    for (repo, indices) in class_indices_by_repo {
        let mut entries: Vec<SharedFnEntry> = Vec::new();
        let mut current_helpers: BTreeMap<String, syn::ItemFn> = BTreeMap::new();
        let mut seen_names: BTreeSet<String> = BTreeSet::new();

        // Include existing `pub fn` helpers from `crates/<shared>/src/lib.rs` as factoring targets.
        if let Some(existing_fns) = existing_shared_fns_by_repo.get(&repo) {
            for ef in existing_fns {
                if !seen_names.insert(ef.symbol.clone()) {
                    continue;
                }
                let Some(sig_key) = extract_lean_sig_key(&ef.item_fn) else {
                    continue;
                };
                let Some((param_types, ret_type)) = parse_sig_key(&sig_key) else {
                    continue;
                };
                let Some(param_names) = extract_simple_param_names(&ef.item_fn) else {
                    continue;
                };
                let ir_node_count =
                    lower_item_fn(&ef.item_fn).map_or(ef.canonical_ir.len(), |ir| ir.node_count());
                current_helpers.insert(ef.symbol.clone(), ef.item_fn.clone());
                entries.push(SharedFnEntry {
                    name: ef.symbol.clone(),
                    param_names,
                    param_types,
                    ret_type,
                    algo_hash: ef.algo_hash.clone(),
                    ir_node_count,
                    unfactored_ast: ef.item_fn.clone(),
                    egraph_self_contained: ef.lean_ctx.helpers.is_empty(),
                    class_idx: None,
                });
            }
        }

        // Add newly planned non-reused canonical functions.
        for &idx in &indices {
            let cls = &classes[idx];
            if cls.reused_existing
                || cls.external_crate_name.is_some()
                || !seen_names.insert(cls.canonical_name.clone())
            {
                continue;
            }
            let Some((param_types, ret_type)) = parse_sig_key(&cls.signature_key) else {
                continue;
            };
            let ast = &class_metas[idx].unfactored_ast;
            let Some(param_names) = extract_simple_param_names(ast) else {
                continue;
            };
            let ir_node_count =
                lower_item_fn(ast).map_or(cls.canonical_ir.len(), |ir| ir.node_count());
            current_helpers.insert(cls.canonical_name.clone(), ast.clone());
            entries.push(SharedFnEntry {
                name: cls.canonical_name.clone(),
                param_names,
                param_types,
                ret_type,
                algo_hash: cls.algo_hash.clone(),
                ir_node_count,
                unfactored_ast: ast.clone(),
                egraph_self_contained: true,
                class_idx: Some(idx),
            });
        }

        let mut call_edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

        // Automatically synthesize parameterized base helpers for >=2 non-reused classes
        // differing only by a single integer or `&str` literal BEFORE `try_literal_specialization`.
        if synthesize_param_bases {
            let mut synth_ctx = ParamSynthContext {
                repo: &repo,
                classes,
                class_metas,
                entries: &mut entries,
                current_helpers: &mut current_helpers,
                seen_names: &mut seen_names,
                call_edges: &mut call_edges,
                synthesized_bases,
            };
            synthesize_param_bases_for_repo(&mut synth_ctx);
        }

        // Deterministic factoring order: higher-arity base helpers first, then smaller-IR
        // specializations, then larger-IR refinements (so depth-2 chains verify cleanly).
        let mut order: Vec<usize> = (0..entries.len())
            .filter(|&i| entries[i].class_idx.is_some())
            .collect();
        order.sort_by(|&a, &b| {
            (
                std::cmp::Reverse(entries[a].param_types.len()),
                entries[a].ir_node_count,
                entries[a].name.as_str(),
            )
                .cmp(&(
                    std::cmp::Reverse(entries[b].param_types.len()),
                    entries[b].ir_node_count,
                    entries[b].name.as_str(),
                ))
        });

        for entry_idx in order {
            let entry = &entries[entry_idx];
            let Some(class_idx) = entry.class_idx else {
                continue;
            };
            if classes[class_idx].factored_from.is_some() {
                continue;
            }
            let unfactored_src = classes[class_idx].canonical_fn_src.clone();
            let verify = FactorVerifyInput {
                fn_name: &entry.name,
                unfactored_ast: &entry.unfactored_ast,
                member_asts: &class_metas[class_idx].member_asts,
                current_helpers: &current_helpers,
                call_edges: &call_edges,
                pre_verified_egraph: false,
            };

            let factored = try_literal_specialization(entry, &unfactored_src, &entries, &verify)
                .or_else(|| try_bool_refinement(entry, &unfactored_src, &entries, &verify));

            if let Some((target_name, factored_ast, factored_src, new_member_proofs)) = factored {
                let cls = &mut classes[class_idx];
                cls.unfactored_fn_src = Some(unfactored_src);
                cls.canonical_fn_src = factored_src;
                cls.factored_from = Some(target_name.clone());
                for (member, proof) in cls.members.iter_mut().zip(new_member_proofs) {
                    member.lean_proof = proof;
                }
                current_helpers.insert(entry.name.clone(), factored_ast);
                call_edges
                    .entry(entry.name.clone())
                    .or_default()
                    .insert(target_name);
            }
        }
    }
}

struct FleetLeafEntry {
    crate_name: String,
    dep_spec: String,
    rel_path: String,
    indexed: IndexedAlgoFn,
    canonical_fn_src: String,
}

fn index_fleet_leaves(
    fleet_leaves: &[FleetLeafSource],
) -> BTreeMap<(String, String), FleetLeafEntry> {
    let mut index: BTreeMap<(String, String), FleetLeafEntry> = BTreeMap::new();

    for (idx, leaf) in fleet_leaves.iter().enumerate() {
        let (_, pub_fn_names) = collect_top_level_names(&leaf.source);
        if pub_fn_names.is_empty() {
            continue;
        }
        let synthetic_repo = format!("__fleet_leaf_{idx}::{}", leaf.crate_name);
        let groups = index_algo_functions(
            &[(synthetic_repo, leaf.rel_path.clone(), leaf.source.clone())],
            1,
        );
        for members in groups.into_values() {
            for m in members {
                if !matches!(m.item_fn.vis, syn::Visibility::Public(_))
                    || !pub_fn_names.contains(&m.symbol)
                {
                    continue;
                }
                let Some(sig_key) = extract_lean_sig_key(&m.item_fn) else {
                    continue;
                };
                // Fail closed unless the leaf helper itself translates soundly to Lean 4.
                let Some(self_proof) = synthesize_lean_equiv_theorem_with_context(
                    &m.item_fn,
                    &m.item_fn,
                    &m.lean_ctx,
                    &m.lean_ctx,
                ) else {
                    continue;
                };
                if check_lean_proof_soundness_tokens(&self_proof).is_err() {
                    continue;
                }
                let canonical_fn_src = format_canonical_fn(&m.item_fn)
                    .unwrap_or_else(|| m.item_fn.to_token_stream().to_string());
                let key = (m.algo_hash.clone(), sig_key);
                let replace = match index.get(&key) {
                    None => true,
                    Some(prev) => {
                        (
                            leaf.crate_name.as_str(),
                            leaf.rel_path.as_str(),
                            m.line,
                            m.symbol.as_str(),
                        ) < (
                            prev.crate_name.as_str(),
                            prev.rel_path.as_str(),
                            prev.indexed.line,
                            prev.indexed.symbol.as_str(),
                        )
                    }
                };
                if replace {
                    index.insert(
                        key,
                        FleetLeafEntry {
                            crate_name: leaf.crate_name.clone(),
                            dep_spec: leaf.dep_spec.clone(),
                            rel_path: leaf.rel_path.clone(),
                            indexed: m,
                            canonical_fn_src,
                        },
                    );
                }
            }
        }
    }
    index
}

/// Plan proof-carrying algorithmic consolidation across `sources` and `manifests`.
///
/// Returns every qualifying equivalence class along with a synthesized Lean 4 equivalence
/// theorem (`canonical ≡ member`) for each candidate member. Callers MUST kernel-verify
/// those Lean 4 theorems before passing the verified member IDs into
/// [`build_algo_consolidation_edits`] / [`build_algo_consolidation_edits_with_witnesses`].
pub fn plan_algo_consolidation(
    sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
    config: &AlgoConsolidateConfig,
) -> Result<AlgoConsolidationPlan, String> {
    plan_algo_consolidation_inner(sources, manifests, &[], config)
}

/// Plan proof-carrying algorithmic consolidation across `sources` and `manifests`,
/// delegating any local workspace function whose `algo_hash` matches an exported top-level
/// `pub fn` in `fleet_leaves` directly to that external leaf crate with a synthesized Lean 4
/// equivalence proof (`leaf_fn ≡ local_fn`).
pub fn plan_algo_consolidation_against_fleet(
    sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
    fleet_leaves: &[FleetLeafSource],
    config: &AlgoConsolidateConfig,
) -> Result<AlgoConsolidationPlan, String> {
    plan_algo_consolidation_inner(sources, manifests, fleet_leaves, config)
}

fn plan_algo_consolidation_inner(
    sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
    fleet_leaves: &[FleetLeafSource],
    config: &AlgoConsolidateConfig,
) -> Result<AlgoConsolidationPlan, String> {
    let shared_crate_name = sanitize_crate_name(&config.shared_crate_name);
    let shared_crate_ident = shared_crate_name.replace('-', "_");
    let shared_lib_path = format!("crates/{shared_crate_name}/src/lib.rs");
    let workspace = WorkspaceGraph::from_manifests(manifests);
    let fleet_index = index_fleet_leaves(fleet_leaves);

    let flat_sources: Vec<(String, String, String)> = sources
        .iter()
        .map(|((repo, path), src)| (repo.clone(), path.clone(), src.clone()))
        .collect();
    let groups = index_algo_functions(&flat_sources, config.min_nodes);

    let mut classes = Vec::new();
    let mut class_metas = Vec::new();
    let mut used_names_per_repo: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut existing_pub_fn_names: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut existing_shared_fns_by_repo: BTreeMap<String, Vec<IndexedAlgoFn>> = BTreeMap::new();

    if config.into_existing_crate {
        for ((repo, path), src) in sources {
            if path != &shared_lib_path {
                continue;
            }
            let (all_names, pub_fn_names) = collect_top_level_names(src);
            used_names_per_repo
                .entry(repo.clone())
                .or_default()
                .extend(all_names);
            existing_pub_fn_names.insert(repo.clone(), pub_fn_names.clone());

            let shared_groups =
                index_algo_functions(&[(repo.clone(), path.clone(), src.clone())], 1);
            let mut indexed = Vec::new();
            for members in shared_groups.into_values() {
                for m in members {
                    if matches!(m.item_fn.vis, syn::Visibility::Public(_))
                        && pub_fn_names.contains(&m.symbol)
                    {
                        indexed.push(m);
                    }
                }
            }
            indexed.sort_by(|a, b| (a.line, a.symbol.as_str()).cmp(&(b.line, b.symbol.as_str())));
            existing_shared_fns_by_repo.insert(repo.clone(), indexed);
        }
    }

    for ((_, algo_hash), members) in groups {
        // Group strictly by `(repo, signature_key)` so we never mix repos or signatures.
        let mut by_repo_sig: BTreeMap<(String, String), Vec<&IndexedAlgoFn>> = BTreeMap::new();
        for m in &members {
            let is_existing_shared_pub = config.into_existing_crate
                && m.path == shared_lib_path
                && matches!(m.item_fn.vis, syn::Visibility::Public(_))
                && existing_pub_fn_names
                    .get(&m.repo)
                    .is_some_and(|names| names.contains(&m.symbol));
            if !is_existing_shared_pub && config.exclude_symbols.contains(&m.symbol) {
                continue;
            }
            if !is_existing_shared_pub
                && let Some(filter) = &config.symbol_filter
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
            // Check if an exported fleet leaf crate `pub fn` matches `(algo_hash, sig_key)`.
            if let Some(leaf) = fleet_index.get(&(algo_hash.clone(), sig_key.clone())) {
                let mut planned_members = Vec::new();
                let mut planned_member_asts = Vec::new();
                let mut skipped = Vec::new();
                let require_existing_dep = leaf.dep_spec.trim().is_empty();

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
                    if krate.name == leaf.crate_name {
                        continue;
                    }
                    if require_existing_dep
                        && !manifests
                            .get(&(m.repo.clone(), krate.manifest_path.clone()))
                            .is_some_and(|src| manifest_declares_dependency(src, &leaf.crate_name))
                    {
                        skipped.push(SkippedConsolidationMember {
                            repo: m.repo.clone(),
                            path: m.path.clone(),
                            symbol: m.symbol.clone(),
                            line: m.line,
                            reason: format!(
                                "crate `{}` does not declare direct dependency `{}` and `dep_spec` is empty",
                                krate.name, leaf.crate_name
                            ),
                        });
                        continue;
                    }
                    if m.item_fn.sig.constness.is_some()
                        && leaf.indexed.item_fn.sig.constness.is_none()
                    {
                        skipped.push(SkippedConsolidationMember {
                            repo: m.repo.clone(),
                            path: m.path.clone(),
                            symbol: m.symbol.clone(),
                            line: m.line,
                            reason: "const fn cannot delegate to non-const shared helper"
                                .to_owned(),
                        });
                        continue;
                    }
                    let Some(param_names) = extract_simple_param_names(&m.item_fn) else {
                        skipped.push(SkippedConsolidationMember {
                            repo: m.repo.clone(),
                            path: m.path.clone(),
                            symbol: m.symbol.clone(),
                            line: m.line,
                            reason:
                                "function parameter pattern is not a simple immutable identifier"
                                    .to_owned(),
                        });
                        continue;
                    };
                    let Some(lean_proof) = synthesize_lean_equiv_theorem_with_context(
                        &leaf.indexed.item_fn,
                        &m.item_fn,
                        &leaf.indexed.lean_ctx,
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
                    if check_lean_proof_soundness_tokens(&lean_proof).is_err() {
                        skipped.push(SkippedConsolidationMember {
                            repo: m.repo.clone(),
                            path: m.path.clone(),
                            symbol: m.symbol.clone(),
                            line: m.line,
                            reason: "Lean 4 equivalence proof failed soundness token check"
                                .to_owned(),
                        });
                        continue;
                    }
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
                    planned_member_asts.push((m.item_fn.clone(), m.lean_ctx.clone()));
                }

                if !planned_members.is_empty() {
                    classes.push(ConsolidationClass {
                        repo,
                        algo_hash: leaf.indexed.algo_hash.clone(),
                        canonical_ir: leaf.indexed.canonical_ir.clone(),
                        signature_key: sig_key,
                        canonical_name: leaf.indexed.symbol.clone(),
                        canonical_fn_src: leaf.canonical_fn_src.clone(),
                        members: planned_members,
                        skipped,
                        reused_existing: true,
                        factored_from: None,
                        unfactored_fn_src: None,
                        external_crate_name: Some(leaf.crate_name.clone()),
                        external_dep_spec: Some(leaf.dep_spec.clone()),
                    });
                    class_metas.push(PlannedClassMeta {
                        unfactored_ast: leaf.indexed.item_fn.clone(),
                        member_asts: planned_member_asts,
                    });
                }
                continue;
            }

            if repo_members.len() < config.min_cluster_size {
                continue;
            }
            // Require at least 2 distinct files to warrant shared-crate consolidation.
            let distinct_files: BTreeSet<&str> =
                repo_members.iter().map(|m| m.path.as_str()).collect();
            if distinct_files.len() < 2 {
                continue;
            }

            let existing_shared = if config.into_existing_crate {
                repo_members.iter().copied().find(|m| {
                    m.path == shared_lib_path
                        && matches!(m.item_fn.vis, syn::Visibility::Public(_))
                        && existing_pub_fn_names
                            .get(&repo)
                            .is_some_and(|names| names.contains(&m.symbol))
                })
            } else {
                None
            };

            let (
                proto,
                canonical_name,
                canonical_fn,
                canonical_fn_src,
                canonical_ctx,
                reused_existing,
            ) = if let Some(existing) = existing_shared {
                let src = format_canonical_fn(&existing.item_fn)
                    .unwrap_or_else(|| existing.item_fn.to_token_stream().to_string());
                (
                    existing,
                    existing.symbol.clone(),
                    existing.item_fn.clone(),
                    src,
                    existing.lean_ctx.clone(),
                    true,
                )
            } else {
                let outside_members: Vec<&IndexedAlgoFn> = repo_members
                    .iter()
                    .copied()
                    .filter(|m| {
                        workspace
                            .crate_for_file(&m.repo, &m.path)
                            .is_none_or(|k| k.name != shared_crate_name)
                    })
                    .collect();
                let Some(proto) = pick_prototype(&outside_members) else {
                    continue;
                };
                let used_names = used_names_per_repo.entry(repo.clone()).or_default();
                let canonical_name = choose_canonical_name(
                    &outside_members,
                    &config.canonical_overrides,
                    used_names,
                );
                let proto_src = sources
                    .get(&(proto.repo.clone(), proto.path.clone()))
                    .map(String::as_str);
                let Some((canonical_fn, canonical_fn_src)) =
                    render_canonical_item_fn(proto, proto_src, &canonical_name)
                else {
                    continue;
                };
                (
                    proto,
                    canonical_name,
                    canonical_fn,
                    canonical_fn_src,
                    LeanSynthesisContext::default(),
                    false,
                )
            };

            let mut planned_members = Vec::new();
            let mut planned_member_asts = Vec::new();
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
                if m.item_fn.sig.constness.is_some() && canonical_fn.sig.constness.is_none() {
                    skipped.push(SkippedConsolidationMember {
                        repo: m.repo.clone(),
                        path: m.path.clone(),
                        symbol: m.symbol.clone(),
                        line: m.line,
                        reason: "const fn cannot delegate to non-const shared helper".to_owned(),
                    });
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
                    &canonical_ctx,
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
                planned_member_asts.push((m.item_fn.clone(), m.lean_ctx.clone()));
            }

            let min_outside = if reused_existing {
                1
            } else {
                config.min_cluster_size
            };
            if planned_members.len() < min_outside {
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
                reused_existing,
                factored_from: None,
                unfactored_fn_src: None,
                external_crate_name: None,
                external_dep_spec: None,
            });
            class_metas.push(PlannedClassMeta {
                unfactored_ast: canonical_fn,
                member_asts: planned_member_asts,
            });
        }
    }

    let mut synthesized_bases = Vec::new();
    if config.factor_shared_crate {
        factor_shared_crate_classes(
            &mut classes,
            &class_metas,
            &existing_shared_fns_by_repo,
            config.synthesize_param_bases,
            &mut synthesized_bases,
        );
    }

    synthesized_bases.sort_by(|a, b| {
        (a.repo.as_str(), a.name.as_str()).cmp(&(b.repo.as_str(), b.name.as_str()))
    });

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
        inline_private: config.inline_private,
        into_existing_crate: config.into_existing_crate,
        emit_proof_cert: config.emit_proof_cert,
        emit_witness_tests: config.emit_witness_tests,
        synthesized_bases,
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
            syn::Item::Fn(f)
                if f.sig.ident == symbol && f.sig.ident.span().start().line == line =>
            {
                return Some(f);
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

// ---------------------------------------------------------------------------
// Private wrapper call-site inlining & deletion
// ---------------------------------------------------------------------------

const SAFE_DELETABLE_FN_ATTRS: &[&str] = &[
    "doc", "inline", "cold", "must_use", "allow", "warn", "expect",
];

fn is_safe_deletable_fn_attrs(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|attr| {
        matches!(attr.style, syn::AttrStyle::Outer)
            && attr
                .path()
                .get_ident()
                .is_some_and(|id| SAFE_DELETABLE_FN_ATTRS.contains(&id.to_string().as_str()))
    })
}

fn find_fn_with_enclosing_items<'a>(
    items: &'a [syn::Item],
    symbol: &str,
    line: usize,
) -> Option<(&'a [syn::Item], &'a syn::ItemFn)> {
    let mut found = Vec::new();
    find_fn_with_enclosing_items_inner(items, symbol, line, &mut found);
    if found.len() == 1 { found.pop() } else { None }
}

fn find_fn_with_enclosing_items_inner<'a>(
    items: &'a [syn::Item],
    symbol: &str,
    line: usize,
    out: &mut Vec<(&'a [syn::Item], &'a syn::ItemFn)>,
) {
    for item in items {
        match item {
            syn::Item::Fn(f)
                if f.sig.ident == symbol && f.sig.ident.span().start().line == line =>
            {
                out.push((items, f));
            }
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    find_fn_with_enclosing_items_inner(inner, symbol, line, out);
                }
            }
            _ => {}
        }
    }
}

/// Widen `[start, end)` to whole lines when the function is alone on them, and swallow one
/// following blank line so no double blank line remains.
fn fn_deletion_span(src: &str, start: usize, end: usize) -> (usize, usize) {
    let line_start = src[..start].rfind('\n').map_or(0, |i| i + 1);
    if !src[line_start..start].trim().is_empty() {
        return (start, end);
    }
    let rest = &src[end..];
    let after_line = match rest.find('\n') {
        Some(nl) if rest[..nl].trim().is_empty() || rest[..nl].trim_start().starts_with("//") => {
            end + nl + 1
        }
        None if rest.trim().is_empty() || rest.trim_start().starts_with("//") => src.len(),
        _ => return (start, end),
    };
    let tail = &src[after_line..];
    let after_blank = match tail.find('\n') {
        Some(nl) if tail[..nl].trim().is_empty() => after_line + nl + 1,
        _ => after_line,
    };
    (line_start, after_blank)
}

fn use_tree_is_super_glob(u: &syn::ItemUse) -> bool {
    if u.leading_colon.is_some() {
        return false;
    }
    matches!(
        &u.tree,
        syn::UseTree::Path(p)
            if p.ident == "super" && matches!(p.tree.as_ref(), syn::UseTree::Glob(_))
    )
}

fn single_super_symbol_ident_span(u: &syn::ItemUse, symbol: &str) -> Option<proc_macro2::Span> {
    if u.leading_colon.is_some()
        || !matches!(u.vis, syn::Visibility::Inherited)
        || !has_only_doc_attrs(&u.attrs)
    {
        return None;
    }
    if let syn::UseTree::Path(p) = &u.tree
        && p.ident == "super"
        && let syn::UseTree::Name(n) = p.tree.as_ref()
        && n.ident.unraw() == symbol
    {
        return Some(n.ident.span());
    }
    None
}

fn item_declares_name(item: &syn::Item, name: &str) -> bool {
    match item {
        syn::Item::Fn(f) => f.sig.ident.unraw() == name,
        syn::Item::Const(c) => c.ident.unraw() == name,
        syn::Item::Static(s) => s.ident.unraw() == name,
        syn::Item::Struct(s) => s.ident.unraw() == name,
        syn::Item::Enum(e) => e.ident.unraw() == name,
        syn::Item::Type(t) => t.ident.unraw() == name,
        syn::Item::Trait(t) => t.ident.unraw() == name,
        syn::Item::Mod(m) => m.ident.unraw() == name,
        syn::Item::ExternCrate(ec) => ec
            .rename
            .as_ref()
            .map_or(ec.ident.unraw() == name, |(_, r)| r.unraw() == name),
        syn::Item::Use(u) => {
            let mut idents = BTreeSet::new();
            collect_stream_idents(u.tree.to_token_stream(), &mut idents);
            idents.contains(name)
        }
        _ => false,
    }
}

fn collect_all_ident_byte_offsets(
    src: &str,
    stream: TokenStream,
    target: &str,
    out: &mut BTreeSet<usize>,
) -> bool {
    for tree in stream {
        match tree {
            TokenTree::Group(g) => {
                if !collect_all_ident_byte_offsets(src, g.stream(), target, out) {
                    return false;
                }
            }
            TokenTree::Ident(id) => {
                if id.unraw() == target {
                    let Some(off) = line_col_to_byte_offset(src, id.span().start()) else {
                        return false;
                    };
                    out.insert(off);
                }
            }
            TokenTree::Literal(lit) => {
                let raw = lit.to_string();
                if (raw.starts_with('"') || raw.starts_with("r\"") || raw.starts_with("r#"))
                    && let Ok(ls) = syn::parse_str::<syn::LitStr>(&raw)
                    && inline_format_captures(&ls.value())
                        .iter()
                        .any(|cap| cap == target)
                {
                    return false;
                }
            }
            TokenTree::Punct(_) => {}
        }
    }
    true
}

fn bind_pat_names_full(pat: &syn::Pat, top: &mut BTreeSet<String>) {
    match pat {
        syn::Pat::Ident(pi) => {
            top.insert(pi.ident.unraw().to_string());
            if let Some((_, sub)) = &pi.subpat {
                bind_pat_names_full(sub, top);
            }
        }
        syn::Pat::Paren(p) => bind_pat_names_full(&p.pat, top),
        syn::Pat::Type(p) => bind_pat_names_full(&p.pat, top),
        syn::Pat::Reference(p) => bind_pat_names_full(&p.pat, top),
        syn::Pat::Or(p) => {
            for c in &p.cases {
                bind_pat_names_full(c, top);
            }
        }
        syn::Pat::Tuple(p) => {
            for e in &p.elems {
                bind_pat_names_full(e, top);
            }
        }
        syn::Pat::TupleStruct(p) => {
            for e in &p.elems {
                bind_pat_names_full(e, top);
            }
        }
        syn::Pat::Slice(p) => {
            for e in &p.elems {
                bind_pat_names_full(e, top);
            }
        }
        syn::Pat::Struct(p) => {
            for f in &p.fields {
                bind_pat_names_full(&f.pat, top);
            }
        }
        _ => {}
    }
}

const KNOWN_EXPR_MACROS: &[&str] = &[
    "assert",
    "assert_eq",
    "assert_ne",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "vec",
    "format",
    "println",
    "eprintln",
    "print",
    "eprint",
    "panic",
];

struct PrivateInlinePlan {
    call_replacements: Vec<(usize, usize)>,
    use_deletions: Vec<(usize, usize)>,
    fn_delete: (usize, usize),
}

struct PrivateCallScanner<'a> {
    src: &'a str,
    symbol: &'a str,
    shared_ident: &'a str,
    expected_arity: usize,
    def_ident_offset: usize,
    rel_depth: usize,
    child_imports_super: bool,
    scopes: Vec<BTreeSet<String>>,
    call_replacements: Vec<(usize, usize)>,
    use_deletions: Vec<(usize, usize)>,
    accounted_ident_offsets: BTreeSet<usize>,
    failed: bool,
}

impl<'a> PrivateCallScanner<'a> {
    fn is_shadowed(&self, name: &str) -> bool {
        self.scopes.iter().rev().any(|s| s.contains(name))
    }

    fn visit_module_items(&mut self, items: &[syn::Item], depth: usize) {
        if self.failed {
            return;
        }
        let saved_depth = self.rel_depth;
        let saved_imports = self.child_imports_super;
        self.rel_depth = depth;

        if depth > 0 {
            let mut has_super_glob = false;
            let mut has_single_super_sym = false;
            for item in items {
                if let syn::Item::Use(u) = item {
                    if depth == 1 && use_tree_is_super_glob(u) {
                        has_super_glob = true;
                    } else if depth == 1
                        && let Some(span) = single_super_symbol_ident_span(u, self.symbol)
                    {
                        has_single_super_sym = true;
                        if let Some(off) = line_col_to_byte_offset(self.src, span.start())
                            && let Some((del_s, del_e, _, _)) = item_deletion_spans(
                                self.src,
                                &u.attrs,
                                u.use_token.span,
                                u.semi_token.span,
                            )
                        {
                            self.accounted_ident_offsets.insert(off);
                            self.use_deletions.push((del_s, del_e));
                        } else {
                            self.failed = true;
                            return;
                        }
                    } else if item_declares_name(item, self.symbol) {
                        self.failed = true;
                        return;
                    }
                } else if item_declares_name(item, self.symbol) {
                    self.failed = true;
                    return;
                }
                if item_declares_name(item, self.shared_ident) {
                    self.failed = true;
                    return;
                }
            }
            self.child_imports_super = depth == 1 && (has_super_glob || has_single_super_sym);
        } else {
            for item in items {
                if item_declares_name(item, self.shared_ident) {
                    self.failed = true;
                    return;
                }
            }
            self.child_imports_super = false;
        }

        for item in items {
            if self.failed {
                break;
            }
            match item {
                syn::Item::Fn(f) => {
                    if let Some(off) = line_col_to_byte_offset(self.src, f.sig.ident.span().start())
                        && off == self.def_ident_offset
                    {
                        continue;
                    }
                    self.visit_fn_like(&f.sig, &f.block);
                }
                syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        self.visit_module_items(inner, depth + 1);
                    }
                }
                syn::Item::Impl(imp) => {
                    for impl_item in &imp.items {
                        match impl_item {
                            syn::ImplItem::Fn(m) => self.visit_fn_like(&m.sig, &m.block),
                            syn::ImplItem::Const(c) => self.visit_expr(&c.expr),
                            syn::ImplItem::Macro(m) => self.visit_macro(&m.mac),
                            _ => {}
                        }
                    }
                }
                syn::Item::Const(c) => self.visit_expr(&c.expr),
                syn::Item::Static(s) => self.visit_expr(&s.expr),
                syn::Item::Macro(m) => self.visit_macro(&m.mac),
                _ => {}
            }
        }

        self.rel_depth = saved_depth;
        self.child_imports_super = saved_imports;
    }

    fn visit_fn_like(&mut self, sig: &syn::Signature, block: &syn::Block) {
        let mut param_scope = BTreeSet::new();
        for input in &sig.inputs {
            if let syn::FnArg::Typed(pt) = input {
                bind_pat_names_full(&pt.pat, &mut param_scope);
            }
        }
        self.scopes.push(param_scope);
        self.visit_block_scoped(block);
        self.scopes.pop();
    }

    fn visit_block_scoped(&mut self, block: &syn::Block) {
        self.scopes.push(BTreeSet::new());
        for stmt in &block.stmts {
            if self.failed {
                break;
            }
            match stmt {
                syn::Stmt::Local(local) => {
                    if let Some(init) = &local.init {
                        self.visit_expr(&init.expr);
                        if let Some((_, div)) = &init.diverge {
                            self.visit_expr(div);
                        }
                    }
                    if let Some(top) = self.scopes.last_mut() {
                        bind_pat_names_full(&local.pat, top);
                    }
                }
                syn::Stmt::Expr(expr, _) => self.visit_expr(expr),
                syn::Stmt::Macro(sm) => self.visit_macro(&sm.mac),
                syn::Stmt::Item(item) => {
                    if matches!(item, syn::Item::Use(_))
                        || item_declares_name(item, self.symbol)
                        || item_declares_name(item, self.shared_ident)
                    {
                        self.failed = true;
                        break;
                    }
                    if let syn::Item::Fn(inner_fn) = item {
                        self.visit_fn_like(&inner_fn.sig, &inner_fn.block);
                    }
                }
            }
        }
        self.scopes.pop();
    }

    fn match_call_path(&self, path: &syn::Path) -> Option<(usize, usize, usize)> {
        if path.leading_colon.is_some()
            || path
                .segments
                .iter()
                .any(|s| !matches!(s.arguments, syn::PathArguments::None))
        {
            return None;
        }
        let segs: Vec<&syn::PathSegment> = path.segments.iter().collect();
        let last = segs.last()?;
        if last.ident.unraw() != self.symbol {
            return None;
        }
        let matches_scope = if segs.len() == 1 {
            (self.rel_depth == 0 || self.child_imports_super) && !self.is_shadowed(self.symbol)
        } else if segs.len() == 2 && segs[0].ident == "self" {
            self.rel_depth == 0
        } else {
            segs.len() == self.rel_depth + 1
                && self.rel_depth >= 1
                && segs[..self.rel_depth].iter().all(|s| s.ident == "super")
        };
        if !matches_scope {
            return None;
        }
        let start = line_col_to_byte_offset(self.src, segs[0].ident.span().start())?;
        let end = line_col_to_byte_offset(self.src, last.ident.span().end())?;
        let ident_start = line_col_to_byte_offset(self.src, last.ident.span().start())?;
        Some((start, end, ident_start))
    }

    fn visit_macro(&mut self, mac: &syn::Macro) {
        if self.failed {
            return;
        }
        let last_seg = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.unraw().to_string())
            .unwrap_or_default();
        if matches!(
            last_seg.as_str(),
            "include" | "paste" | "concat_idents" | "macro_rules"
        ) {
            self.failed = true;
            return;
        }

        let mut token_idents = BTreeSet::new();
        collect_stream_idents(mac.tokens.clone(), &mut token_idents);
        if !token_idents.contains(self.symbol) {
            return;
        }

        if last_seg == "matches" {
            let parsed = syn::parse::Parser::parse2(
                |input: syn::parse::ParseStream<'_>| {
                    let expr: syn::Expr = input.parse()?;
                    let _comma: syn::Token![,] = input.parse()?;
                    let _pat: syn::Pat = syn::Pat::parse_multi_with_leading_vert(input)?;
                    let guard = if input.peek(syn::Token![if]) {
                        let _if_tok: syn::Token![if] = input.parse()?;
                        Some(input.parse::<syn::Expr>()?)
                    } else {
                        None
                    };
                    let _ = input.parse::<Option<syn::Token![,]>>();
                    Ok((expr, guard))
                },
                mac.tokens.clone(),
            );
            match parsed {
                Ok((expr, guard)) => {
                    self.visit_expr(&expr);
                    if let Some(g) = guard {
                        self.visit_expr(&g);
                    }
                }
                Err(_) => self.failed = true,
            }
            return;
        }

        if KNOWN_EXPR_MACROS.contains(&last_seg.as_str()) {
            if let Ok(exprs) = syn::parse::Parser::parse2(
                syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated,
                mac.tokens.clone(),
            ) {
                for expr in &exprs {
                    self.visit_expr(expr);
                }
                return;
            }
            if last_seg == "vec"
                && let Ok((elem, count)) = syn::parse::Parser::parse2(
                    |input: syn::parse::ParseStream<'_>| {
                        let e: syn::Expr = input.parse()?;
                        let _semi: syn::Token![;] = input.parse()?;
                        let c: syn::Expr = input.parse()?;
                        Ok((e, c))
                    },
                    mac.tokens.clone(),
                )
            {
                self.visit_expr(&elem);
                self.visit_expr(&count);
                return;
            }
        }

        self.failed = true;
    }
}

impl<'ast> Visit<'ast> for PrivateCallScanner<'_> {
    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.visit_block_scoped(node);
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if self.failed {
            return;
        }
        if let syn::Expr::Path(ep) = node.func.as_ref()
            && ep.qself.is_none()
            && let Some((start, end, ident_start)) = self.match_call_path(&ep.path)
        {
            if node.args.len() != self.expected_arity || self.is_shadowed(self.shared_ident) {
                self.failed = true;
                return;
            }
            self.call_replacements.push((start, end));
            self.accounted_ident_offsets.insert(ident_start);
            for arg in &node.args {
                self.visit_expr(arg);
            }
            return;
        }
        syn::visit::visit_expr_call(self, node);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        let mut inner = BTreeSet::new();
        for pat in &node.inputs {
            bind_pat_names_full(pat, &mut inner);
        }
        self.scopes.push(inner);
        self.visit_expr(&node.body);
        self.scopes.pop();
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        let mut inner = BTreeSet::new();
        bind_pat_names_full(&node.pat, &mut inner);
        self.scopes.push(inner);
        if let Some((_, guard)) = &node.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&node.body);
        self.scopes.pop();
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        let mut inner = BTreeSet::new();
        bind_pat_names_full(&node.pat, &mut inner);
        self.scopes.push(inner);
        self.visit_block_scoped(&node.body);
        self.scopes.pop();
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        if let syn::Expr::Let(el) = node.cond.as_ref() {
            self.visit_expr(&el.expr);
            let mut inner = BTreeSet::new();
            bind_pat_names_full(&el.pat, &mut inner);
            self.scopes.push(inner);
            self.visit_block_scoped(&node.then_branch);
            self.scopes.pop();
            if let Some((_, els)) = &node.else_branch {
                self.visit_expr(els);
            }
            return;
        }
        syn::visit::visit_expr_if(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        if let syn::Expr::Let(el) = node.cond.as_ref() {
            self.visit_expr(&el.expr);
            let mut inner = BTreeSet::new();
            bind_pat_names_full(&el.pat, &mut inner);
            self.scopes.push(inner);
            self.visit_block_scoped(&node.body);
            self.scopes.pop();
            return;
        }
        syn::visit::visit_expr_while(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        PrivateCallScanner::visit_macro(self, node);
    }
}

fn plan_private_wrapper_inline(
    src: &str,
    file: &syn::File,
    symbol: &str,
    line: usize,
    shared_ident: &str,
    expected_arity: usize,
) -> Option<PrivateInlinePlan> {
    let (enclosing_items, item_fn) = find_fn_with_enclosing_items(&file.items, symbol, line)?;
    if !matches!(item_fn.vis, syn::Visibility::Inherited) {
        return None;
    }
    if !is_safe_deletable_fn_attrs(&item_fn.attrs) {
        return None;
    }
    if items_have_out_of_line_mod_or_include(enclosing_items) {
        return None;
    }

    let fn_start = fn_item_start_byte(src, &item_fn.attrs, &item_fn.vis, &item_fn.sig).ok()?;
    let (_, fn_end) = block_byte_span(src, &item_fn.block).ok()?;
    let fn_delete = fn_deletion_span(src, fn_start, fn_end);
    let def_ident_offset = line_col_to_byte_offset(src, item_fn.sig.ident.span().start())?;

    // Reject rustdoc references to `symbol` outside the deleted function itself.
    if file_docs_reference_ident(src, file, symbol, &[(fn_start, fn_end)]) {
        return None;
    }
    // Reject self-recursive functions or bodies referencing `symbol`.
    let mut body_idents = BTreeSet::new();
    collect_stream_idents(item_fn.block.to_token_stream(), &mut body_idents);
    if body_idents.contains(symbol) {
        return None;
    }

    let mut scanner = PrivateCallScanner {
        src,
        symbol,
        shared_ident,
        expected_arity,
        def_ident_offset,
        rel_depth: 0,
        child_imports_super: false,
        scopes: Vec::new(),
        call_replacements: Vec::new(),
        use_deletions: Vec::new(),
        accounted_ident_offsets: BTreeSet::new(),
        failed: false,
    };
    scanner.visit_module_items(enclosing_items, 0);
    if scanner.failed {
        return None;
    }

    // Golden soundness audit: EVERY occurrence of `symbol` as an ident token in the enclosing
    // module (excluding the function definition itself) MUST be an accounted-for direct call
    // or single-leaf `use super::symbol;` deletion.
    let mut all_mentions = BTreeSet::new();
    for item in enclosing_items {
        if !collect_all_ident_byte_offsets(src, item.to_token_stream(), symbol, &mut all_mentions) {
            return None;
        }
    }
    all_mentions.remove(&def_ident_offset);
    if !all_mentions
        .iter()
        .all(|off| scanner.accounted_ident_offsets.contains(off))
    {
        return None;
    }

    scanner.call_replacements.sort_unstable();
    scanner.call_replacements.dedup();
    scanner.use_deletions.sort_unstable();
    scanner.use_deletions.dedup();
    Some(PrivateInlinePlan {
        call_replacements: scanner.call_replacements,
        use_deletions: scanner.use_deletions,
        fn_delete,
    })
}

fn manifest_declares_dependency(manifest_src: &str, dep_name: &str) -> bool {
    manifest_src
        .parse::<toml::Table>()
        .ok()
        .and_then(|t| {
            t.get("dependencies")
                .and_then(toml::Value::as_table)
                .cloned()
        })
        .is_some_and(|deps| deps.contains_key(dep_name))
}

fn span_overlaps_existing(
    span: (usize, usize),
    edits: &[FileEdit],
    repo: &str,
    path: &str,
) -> bool {
    edits.iter().any(|e| {
        e.repo == repo
            && e.path == path
            && e.kind == FileEditKind::ReplaceSpan
            && ((span.0 < e.end_byte && e.start_byte < span.1) || span.0 == e.start_byte)
    })
}

struct ActiveClassBundle<'a> {
    cls: &'a ConsolidationClass,
    members: Vec<ActiveMemberSpec>,
}

struct ActiveMemberSpec {
    member: ConsolidationMember,
    body_span: (usize, usize),
    fn_span: (usize, usize),
}

// ---------------------------------------------------------------------------
// Persistent Lean 4 proof certificate & `#![no_std]` drift witness tests
// ---------------------------------------------------------------------------

/// Strip the top-level preamble (`-- ...`, `import ...`, `set_option ...`) from a freshly
/// synthesized Lean 4 bundle and disambiguate any `VeinEquiv_*` namespaces that already
/// appear in `existing_cert` so appending yields a valid single Lean 4 module.
fn prepare_appended_lean_bundle(existing_cert: &str, fresh_bundle: &str) -> Result<String, String> {
    let mut existing_ns = BTreeSet::new();
    for line in existing_cert.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("namespace ") {
            let name = rest.trim();
            if !name.is_empty() {
                existing_ns.insert(name.to_owned());
            }
        }
    }

    let mut body_lines = Vec::new();
    let mut past_preamble = false;
    for line in fresh_bundle.lines() {
        let trimmed = line.trim();
        if !past_preamble
            && (trimmed.is_empty()
                || trimmed.starts_with("-- Auto-generated")
                || trimmed.starts_with("import ")
                || trimmed.starts_with("set_option "))
        {
            continue;
        }
        past_preamble = true;
        body_lines.push(line.to_owned());
    }

    let mut renames: BTreeMap<String, String> = BTreeMap::new();
    for line in &body_lines {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("namespace ") {
            let orig = rest.trim();
            if !orig.is_empty() && existing_ns.contains(orig) && !renames.contains_key(orig) {
                let mut suffix = 2usize;
                let fresh = loop {
                    let cand = format!("{orig}_inc_{suffix}");
                    if !existing_ns.contains(&cand) {
                        existing_ns.insert(cand.clone());
                        break cand;
                    }
                    suffix += 1;
                };
                renames.insert(orig.to_owned(), fresh);
            }
        }
    }

    let mut out = String::new();
    for line in body_lines {
        let trimmed = line.trim();
        if let Some(orig) = trimmed.strip_prefix("namespace ")
            && let Some(new_ns) = renames.get(orig.trim())
        {
            let _ = writeln!(out, "namespace {new_ns}");
        } else if let Some(orig) = trimmed.strip_prefix("end ")
            && let Some(new_ns) = renames.get(orig.trim())
        {
            let _ = writeln!(out, "end {new_ns}");
        } else {
            let _ = writeln!(out, "{line}");
        }
    }
    check_lean_proof_soundness_tokens(&out)?;
    Ok(out)
}

#[derive(Clone)]
enum EvalVal {
    Bool(bool),
    Usize(usize),
    U8(u8),
    Char(char),
    Str(String),
    OptStr(Option<String>),
}

enum EvalFlow {
    Value(EvalVal),
    Return(EvalVal),
}

fn eval_str_bool_fn(fn_src: &str, input: &str) -> Option<bool> {
    let parsed: syn::ItemFn = syn::parse_str(fn_src).ok()?;
    let params = extract_simple_param_names(&parsed)?;
    if params.len() != 1 {
        return None;
    }
    let mut env = BTreeMap::new();
    env.insert(params[0].clone(), EvalVal::Str(input.to_owned()));
    match eval_block(&parsed.block, &mut env)? {
        EvalFlow::Value(EvalVal::Bool(b)) | EvalFlow::Return(EvalVal::Bool(b)) => Some(b),
        _ => None,
    }
}

fn eval_block(block: &syn::Block, env: &mut BTreeMap<String, EvalVal>) -> Option<EvalFlow> {
    let saved = env.clone();
    let mut last = EvalVal::Bool(false);
    let len = block.stmts.len();
    for (idx, stmt) in block.stmts.iter().enumerate() {
        match stmt {
            syn::Stmt::Local(local) => {
                let init = local.init.as_ref()?;
                if init.diverge.is_some() {
                    return None;
                }
                let val = match eval_expr(&init.expr, env)? {
                    EvalFlow::Value(v) => v,
                    ret @ EvalFlow::Return(_) => {
                        *env = saved;
                        return Some(ret);
                    }
                };
                let syn::Pat::Ident(pi) = &local.pat else {
                    return None;
                };
                env.insert(pi.ident.to_string(), val);
            }
            syn::Stmt::Expr(expr, semi) => match eval_expr(expr, env)? {
                EvalFlow::Value(v) => {
                    if idx + 1 == len && semi.is_none() {
                        last = v;
                    }
                }
                ret @ EvalFlow::Return(_) => {
                    *env = saved;
                    return Some(ret);
                }
            },
            _ => return None,
        }
    }
    *env = saved;
    Some(EvalFlow::Value(last))
}

fn eval_expr_val(expr: &syn::Expr, env: &mut BTreeMap<String, EvalVal>) -> Option<EvalVal> {
    match eval_expr(expr, env)? {
        EvalFlow::Value(v) => Some(v),
        EvalFlow::Return(_) => None,
    }
}

fn eval_closure_bool(
    cl: &syn::ExprClosure,
    arg_val: EvalVal,
    env: &BTreeMap<String, EvalVal>,
) -> Option<bool> {
    if cl.inputs.len() != 1 {
        return None;
    }
    let mut pat = &cl.inputs[0];
    while let syn::Pat::Paren(p) = pat {
        pat = &p.pat;
    }
    if let syn::Pat::Type(pt) = pat {
        pat = &pt.pat;
    }
    let syn::Pat::Ident(pi) = pat else {
        return None;
    };
    let mut child = env.clone();
    child.insert(pi.ident.to_string(), arg_val);
    match eval_expr(&cl.body, &mut child)? {
        EvalFlow::Value(EvalVal::Bool(b)) | EvalFlow::Return(EvalVal::Bool(b)) => Some(b),
        _ => None,
    }
}

fn eval_range_contains(
    range: &syn::ExprRange,
    needle: &EvalVal,
    env: &mut BTreeMap<String, EvalVal>,
) -> Option<bool> {
    let start = eval_expr_val(range.start.as_deref()?, env)?;
    let end = eval_expr_val(range.end.as_deref()?, env)?;
    let inclusive = matches!(range.limits, syn::RangeLimits::Closed(_));
    match (start, end, needle) {
        (EvalVal::U8(a), EvalVal::U8(b), EvalVal::U8(x)) => Some(if inclusive {
            *x >= a && *x <= b
        } else {
            *x >= a && *x < b
        }),
        (EvalVal::Char(a), EvalVal::Char(b), EvalVal::Char(x)) => Some(if inclusive {
            *x >= a && *x <= b
        } else {
            *x >= a && *x < b
        }),
        (EvalVal::Usize(a), EvalVal::Usize(b), EvalVal::Usize(x)) => Some(if inclusive {
            *x >= a && *x <= b
        } else {
            *x >= a && *x < b
        }),
        _ => None,
    }
}

fn eval_expr(expr: &syn::Expr, env: &mut BTreeMap<String, EvalVal>) -> Option<EvalFlow> {
    match strip_parens_ref(expr) {
        syn::Expr::Lit(el) => match &el.lit {
            syn::Lit::Bool(lb) => Some(EvalFlow::Value(EvalVal::Bool(lb.value))),
            syn::Lit::Int(li) => {
                let n = li.base10_parse::<usize>().ok()?;
                Some(EvalFlow::Value(EvalVal::Usize(n)))
            }
            syn::Lit::Byte(lb) => Some(EvalFlow::Value(EvalVal::U8(lb.value()))),
            syn::Lit::Char(lc) => Some(EvalFlow::Value(EvalVal::Char(lc.value()))),
            syn::Lit::Str(ls) => Some(EvalFlow::Value(EvalVal::Str(ls.value()))),
            _ => None,
        },
        syn::Expr::Path(ep) if ep.qself.is_none() => {
            let ident = ep.path.get_ident()?;
            let val = env.get(&ident.to_string())?.clone();
            Some(EvalFlow::Value(val))
        }
        syn::Expr::Reference(er) => eval_expr(&er.expr, env),
        syn::Expr::Unary(eu) => match eu.op {
            syn::UnOp::Not(_) => match eval_expr_val(&eu.expr, env)? {
                EvalVal::Bool(b) => Some(EvalFlow::Value(EvalVal::Bool(!b))),
                _ => None,
            },
            _ => None,
        },
        syn::Expr::Return(ret) => {
            let val = eval_expr_val(ret.expr.as_deref()?, env)?;
            Some(EvalFlow::Return(val))
        }
        syn::Expr::Block(eb) => eval_block(&eb.block, env),
        syn::Expr::If(ei) => {
            let cond = match eval_expr_val(&ei.cond, env)? {
                EvalVal::Bool(b) => b,
                _ => return None,
            };
            if cond {
                eval_block(&ei.then_branch, env)
            } else if let Some((_, els)) = &ei.else_branch {
                eval_expr(els, env)
            } else {
                Some(EvalFlow::Value(EvalVal::Bool(false)))
            }
        }
        syn::Expr::Binary(eb) => match eb.op {
            syn::BinOp::And(_) => {
                let EvalVal::Bool(lhs) = eval_expr_val(&eb.left, env)? else {
                    return None;
                };
                if !lhs {
                    return Some(EvalFlow::Value(EvalVal::Bool(false)));
                }
                let EvalVal::Bool(rhs) = eval_expr_val(&eb.right, env)? else {
                    return None;
                };
                Some(EvalFlow::Value(EvalVal::Bool(rhs)))
            }
            syn::BinOp::Or(_) => {
                let EvalVal::Bool(lhs) = eval_expr_val(&eb.left, env)? else {
                    return None;
                };
                if lhs {
                    return Some(EvalFlow::Value(EvalVal::Bool(true)));
                }
                let EvalVal::Bool(rhs) = eval_expr_val(&eb.right, env)? else {
                    return None;
                };
                Some(EvalFlow::Value(EvalVal::Bool(rhs)))
            }
            _ => {
                let lhs = eval_expr_val(&eb.left, env)?;
                let rhs = eval_expr_val(&eb.right, env)?;
                let res = match (lhs, rhs) {
                    (EvalVal::Usize(a), EvalVal::Usize(b)) => match eb.op {
                        syn::BinOp::Eq(_) => a == b,
                        syn::BinOp::Ne(_) => a != b,
                        syn::BinOp::Lt(_) => a < b,
                        syn::BinOp::Le(_) => a <= b,
                        syn::BinOp::Gt(_) => a > b,
                        syn::BinOp::Ge(_) => a >= b,
                        _ => return None,
                    },
                    (EvalVal::U8(a), EvalVal::U8(b)) => match eb.op {
                        syn::BinOp::Eq(_) => a == b,
                        syn::BinOp::Ne(_) => a != b,
                        syn::BinOp::Lt(_) => a < b,
                        syn::BinOp::Le(_) => a <= b,
                        syn::BinOp::Gt(_) => a > b,
                        syn::BinOp::Ge(_) => a >= b,
                        _ => return None,
                    },
                    (EvalVal::Char(a), EvalVal::Char(b)) => match eb.op {
                        syn::BinOp::Eq(_) => a == b,
                        syn::BinOp::Ne(_) => a != b,
                        syn::BinOp::Lt(_) => a < b,
                        syn::BinOp::Le(_) => a <= b,
                        syn::BinOp::Gt(_) => a > b,
                        syn::BinOp::Ge(_) => a >= b,
                        _ => return None,
                    },
                    (EvalVal::Bool(a), EvalVal::Bool(b)) => match eb.op {
                        syn::BinOp::Eq(_) => a == b,
                        syn::BinOp::Ne(_) => a != b,
                        _ => return None,
                    },
                    _ => return None,
                };
                Some(EvalFlow::Value(EvalVal::Bool(res)))
            }
        },
        syn::Expr::MethodCall(mc) => {
            let method = mc.method.to_string();
            // Special case: `(a..=b).contains(&x)`
            if method == "contains"
                && mc.args.len() == 1
                && let syn::Expr::Range(range) = strip_parens_ref(&mc.receiver)
            {
                let needle = eval_expr_val(&mc.args[0], env)?;
                return Some(EvalFlow::Value(EvalVal::Bool(eval_range_contains(
                    range, &needle, env,
                )?)));
            }
            // Special case: `s.bytes().all(|b| ...)` / `s.bytes().any(|b| ...)` / `s.chars().all/any`
            if (method == "all" || method == "any")
                && mc.args.len() == 1
                && let syn::Expr::Closure(cl) = strip_parens_ref(&mc.args[0])
                && let syn::Expr::MethodCall(inner_mc) = strip_parens_ref(&mc.receiver)
                && inner_mc.args.is_empty()
            {
                let iter_kind = inner_mc.method.to_string();
                let EvalVal::Str(s) = eval_expr_val(&inner_mc.receiver, env)? else {
                    return None;
                };
                let is_all = method == "all";
                if iter_kind == "bytes" {
                    for b in s.bytes() {
                        let ok = eval_closure_bool(cl, EvalVal::U8(b), env)?;
                        if is_all && !ok {
                            return Some(EvalFlow::Value(EvalVal::Bool(false)));
                        }
                        if !is_all && ok {
                            return Some(EvalFlow::Value(EvalVal::Bool(true)));
                        }
                    }
                    return Some(EvalFlow::Value(EvalVal::Bool(is_all)));
                }
                if iter_kind == "chars" {
                    for ch in s.chars() {
                        let ok = eval_closure_bool(cl, EvalVal::Char(ch), env)?;
                        if is_all && !ok {
                            return Some(EvalFlow::Value(EvalVal::Bool(false)));
                        }
                        if !is_all && ok {
                            return Some(EvalFlow::Value(EvalVal::Bool(true)));
                        }
                    }
                    return Some(EvalFlow::Value(EvalVal::Bool(is_all)));
                }
            }

            let recv = eval_expr_val(&mc.receiver, env)?;
            match (recv, method.as_str()) {
                (EvalVal::Str(s), "len") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Usize(s.len())))
                }
                (EvalVal::Str(s), "is_empty") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(s.is_empty())))
                }
                (EvalVal::Str(s), "starts_with") if mc.args.len() == 1 => {
                    let EvalVal::Str(p) = eval_expr_val(&mc.args[0], env)? else {
                        return None;
                    };
                    Some(EvalFlow::Value(EvalVal::Bool(s.starts_with(&p))))
                }
                (EvalVal::Str(s), "ends_with") if mc.args.len() == 1 => {
                    let EvalVal::Str(p) = eval_expr_val(&mc.args[0], env)? else {
                        return None;
                    };
                    Some(EvalFlow::Value(EvalVal::Bool(s.ends_with(&p))))
                }
                (EvalVal::Str(s), "strip_prefix") if mc.args.len() == 1 => {
                    let EvalVal::Str(p) = eval_expr_val(&mc.args[0], env)? else {
                        return None;
                    };
                    Some(EvalFlow::Value(EvalVal::OptStr(
                        s.strip_prefix(&p).map(str::to_owned),
                    )))
                }
                (EvalVal::Str(s), "strip_suffix") if mc.args.len() == 1 => {
                    let EvalVal::Str(p) = eval_expr_val(&mc.args[0], env)? else {
                        return None;
                    };
                    Some(EvalFlow::Value(EvalVal::OptStr(
                        s.strip_suffix(&p).map(str::to_owned),
                    )))
                }
                (EvalVal::OptStr(opt), "is_some") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(opt.is_some())))
                }
                (EvalVal::OptStr(opt), "is_none") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(opt.is_none())))
                }
                (EvalVal::OptStr(opt), "is_some_and") if mc.args.len() == 1 => {
                    let syn::Expr::Closure(cl) = strip_parens_ref(&mc.args[0]) else {
                        return None;
                    };
                    let res = match opt {
                        Some(rest) => eval_closure_bool(cl, EvalVal::Str(rest), env)?,
                        None => false,
                    };
                    Some(EvalFlow::Value(EvalVal::Bool(res)))
                }
                (EvalVal::U8(b), "is_ascii_hexdigit") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(b.is_ascii_hexdigit())))
                }
                (EvalVal::U8(b), "is_ascii_digit") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(b.is_ascii_digit())))
                }
                (EvalVal::U8(b), "is_ascii_lowercase") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(b.is_ascii_lowercase())))
                }
                (EvalVal::U8(b), "is_ascii_uppercase") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(b.is_ascii_uppercase())))
                }
                (EvalVal::U8(b), "is_ascii_alphabetic") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(b.is_ascii_alphabetic())))
                }
                (EvalVal::U8(b), "is_ascii_alphanumeric") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(b.is_ascii_alphanumeric())))
                }
                (EvalVal::U8(b), "is_ascii") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(b.is_ascii())))
                }
                (EvalVal::Char(c), "is_ascii_hexdigit") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(c.is_ascii_hexdigit())))
                }
                (EvalVal::Char(c), "is_ascii_digit") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(c.is_ascii_digit())))
                }
                (EvalVal::Char(c), "is_ascii_lowercase") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(c.is_ascii_lowercase())))
                }
                (EvalVal::Char(c), "is_ascii_uppercase") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(c.is_ascii_uppercase())))
                }
                (EvalVal::Char(c), "is_ascii_alphabetic") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(c.is_ascii_alphabetic())))
                }
                (EvalVal::Char(c), "is_ascii_alphanumeric") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(c.is_ascii_alphanumeric())))
                }
                (EvalVal::Char(c), "is_ascii") if mc.args.is_empty() => {
                    Some(EvalFlow::Value(EvalVal::Bool(c.is_ascii())))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn synthesize_fallback_str_witness(fn_src: &str) -> Option<String> {
    let parsed: syn::ItemFn = syn::parse_str(fn_src).ok()?;
    let lits = collect_candidate_literals(&parsed.block);
    let mut lengths = BTreeSet::new();
    if let Some(ints) = lits.get("INT") {
        for raw in ints {
            if let Ok(lit) = syn::parse_str::<syn::LitInt>(raw)
                && let Ok(n) = lit.base10_parse::<usize>()
                && (1..=256).contains(&n)
            {
                lengths.insert(n);
            }
        }
    }
    let mut prefixes = BTreeSet::new();
    if let Some(strs) = lits.get("&str") {
        for raw in strs {
            if let Ok(lit) = syn::parse_str::<syn::LitStr>(raw) {
                let v = lit.value();
                if !v.is_empty() && v.len() <= 64 {
                    prefixes.insert(v);
                }
            }
        }
    }

    let mut probes: Vec<String> = Vec::new();
    for pfx in &prefixes {
        for &n in &lengths {
            probes.push(format!("{pfx}{}", "A".repeat(n)));
            probes.push(format!("{pfx}{}", "!".repeat(n)));
        }
    }
    for &n in &lengths {
        probes.push("A".repeat(n));
        probes.push("!".repeat(n));
    }
    probes.push(String::new());
    probes.push("A".to_owned());
    probes.push("!".to_owned());

    probes
        .into_iter()
        .find(|cand| eval_str_bool_fn(fn_src, cand) == Some(false))
}

fn choose_witness_tests_mod_name(existing_names: &BTreeSet<String>) -> String {
    if !existing_names.contains("witness_tests") {
        return "witness_tests".to_owned();
    }
    let mut idx = 2usize;
    loop {
        let cand = format!("witness_tests_{idx}");
        if !existing_names.contains(&cand) {
            return cand;
        }
        idx += 1;
    }
}

fn render_witness_tests_module(mod_name: &str, assertions: &BTreeSet<(String, String)>) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "#[cfg(test)]");
    let _ = writeln!(out, "mod {mod_name} {{");
    let _ = writeln!(out, "    use super::*;");
    let _ = writeln!(out);
    let _ = writeln!(out, "    #[test]");
    let _ = writeln!(out, "    fn rejects_drifted_witnesses() {{");
    for (fn_name, witness) in assertions {
        let _ = writeln!(out, "        assert!(!{fn_name}({witness:?}));");
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    out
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
    build_algo_consolidation_edits_with_witnesses(
        plan,
        verified_member_ids,
        adopted_drift_by_algo_hash,
        &BTreeMap::new(),
        sources,
        manifests,
    )
}

/// Build exact, non-overlapping byte-valid `FileEdit`s strictly for members whose Lean 4
/// equivalence proof appears in `verified_member_ids`, plus any explicitly opted-in
/// `adopted_drift_by_algo_hash` sites and optional `drift_witnesses`
/// (`canonical_algo_hash -> Vec<String>` of full-string witnesses that the canonical helper
/// must reject).
pub fn build_algo_consolidation_edits_with_witnesses(
    plan: &AlgoConsolidationPlan,
    verified_member_ids: &BTreeSet<String>,
    adopted_drift_by_algo_hash: &BTreeMap<String, Vec<DriftSite>>,
    drift_witnesses: &BTreeMap<String, Vec<String>>,
    sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
) -> Result<AlgoConsolidationEdits, String> {
    let workspace = WorkspaceGraph::from_manifests(manifests);
    let shared_name = &plan.shared_crate_name;
    let shared_ident = &plan.shared_crate_ident;
    let member_dir = format!("crates/{shared_name}");
    let shared_lib_path = format!("{member_dir}/src/lib.rs");

    // Track already-rewritten `(repo, path, line, symbol)` so no function is edited twice.
    let mut rewritten_keys: BTreeSet<(String, String, usize, String)> = BTreeSet::new();
    let mut active_bundles: Vec<ActiveClassBundle<'_>> = Vec::new();
    let mut all_replaced_fn_spans: BTreeMap<SourceKey, Vec<(usize, usize)>> = BTreeMap::new();

    // Pass 1: resolve active consolidated classes & members before emitting edits so
    // factoring target availability and cross-member call-site overlaps are known upfront.
    for cls in &plan.classes {
        let target_crate_name = cls.external_crate_name.as_deref().unwrap_or(shared_name);
        let ext_requires_existing_dep = cls.external_crate_name.is_some()
            && cls
                .external_dep_spec
                .as_deref()
                .unwrap_or("")
                .trim()
                .is_empty();

        let mut active_members: Vec<ConsolidationMember> = cls
            .members
            .iter()
            .filter(|m| verified_member_ids.contains(&m.id))
            .filter(|m| {
                if !ext_requires_existing_dep {
                    return true;
                }
                manifests
                    .get(&(m.repo.clone(), m.manifest_path.clone()))
                    .is_some_and(|src| manifest_declares_dependency(src, target_crate_name))
            })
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
                let canonical_is_const = syn::parse_str::<syn::ItemFn>(&cls.canonical_fn_src)
                    .is_ok_and(|f| f.sig.constness.is_some());
                if item_fn.sig.constness.is_some() && !canonical_is_const {
                    continue;
                }
                let Some(param_names) = extract_simple_param_names(item_fn) else {
                    continue;
                };
                let Some(krate) = workspace.crate_for_file(&site.repo, &site.path) else {
                    continue;
                };
                if krate.name == target_crate_name {
                    continue;
                }
                if ext_requires_existing_dep
                    && !manifests
                        .get(&(site.repo.clone(), krate.manifest_path.clone()))
                        .is_some_and(|msrc| manifest_declares_dependency(msrc, target_crate_name))
                {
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

        let min_needed = if cls.reused_existing || cls.external_crate_name.is_some() {
            1
        } else {
            2
        };
        if active_members.len() < min_needed {
            continue;
        }

        let mut specs = Vec::new();
        for m in active_members {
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
            let canonical_is_const = syn::parse_str::<syn::ItemFn>(&cls.canonical_fn_src)
                .is_ok_and(|f| f.sig.constness.is_some());
            if item_fn.sig.constness.is_some() && !canonical_is_const {
                continue;
            }
            let Ok(body_span) = block_byte_span(src, &item_fn.block) else {
                continue;
            };
            let fn_start = fn_item_start_byte(src, &item_fn.attrs, &item_fn.vis, &item_fn.sig)
                .unwrap_or(body_span.0);
            specs.push(ActiveMemberSpec {
                member: m,
                body_span,
                fn_span: (fn_start, body_span.1),
            });
        }

        if specs.len() < min_needed {
            continue;
        }

        for spec in &specs {
            all_replaced_fn_spans
                .entry((spec.member.repo.clone(), spec.member.path.clone()))
                .or_default()
                .push(spec.fn_span);
        }
        active_bundles.push(ActiveClassBundle {
            cls,
            members: specs,
        });
    }

    // Compute which shared-crate functions will be present in each repo (existing `pub fn`s
    // in `crates/<shared>/src/lib.rs`, referenced synthesized base helpers, and newly emitted
    // active canonical helpers) so any factored function whose target was dropped under
    // partial verification falls back cleanly to its self-contained unfactored source.
    let mut existing_all_names_by_repo: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut available_fns_by_repo: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for ((repo, path), src) in sources {
        if path == &shared_lib_path {
            let (all_names, pub_fns) = collect_top_level_names(src);
            existing_all_names_by_repo
                .entry(repo.clone())
                .or_default()
                .extend(all_names);
            available_fns_by_repo
                .entry(repo.clone())
                .or_default()
                .extend(pub_fns);
        }
    }
    for bundle in &active_bundles {
        if bundle.cls.external_crate_name.is_none() {
            available_fns_by_repo
                .entry(bundle.cls.repo.clone())
                .or_default()
                .insert(bundle.cls.canonical_name.clone());
        }
    }

    // Emit each synthesized base helper when at least one referencing local class is active.
    let mut new_lib_fns_by_repo: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut synthesized_base_helpers = 0usize;
    for sb in &plan.synthesized_bases {
        let referenced = active_bundles.iter().any(|b| {
            b.cls.repo == sb.repo
                && !b.cls.reused_existing
                && b.cls.external_crate_name.is_none()
                && b.cls.factored_from.as_deref() == Some(sb.name.as_str())
        });
        if !referenced {
            continue;
        }
        let already_present = available_fns_by_repo
            .get(&sb.repo)
            .is_some_and(|avail| avail.contains(&sb.name));
        if !already_present {
            available_fns_by_repo
                .entry(sb.repo.clone())
                .or_default()
                .insert(sb.name.clone());
            new_lib_fns_by_repo
                .entry(sb.repo.clone())
                .or_default()
                .push((sb.name.clone(), sb.fn_src.clone()));
            synthesized_base_helpers += 1;
        }
    }

    let mut edits: Vec<FileEdit> = Vec::new();
    let mut active_local_repos: BTreeSet<String> = BTreeSet::new();
    let mut verified_matches_by_repo: BTreeMap<String, Vec<AlgoEquivalenceMatch>> = BTreeMap::new();
    let mut witness_assertions_by_repo: BTreeMap<String, BTreeSet<(String, String)>> =
        BTreeMap::new();
    // `(repo, manifest_path, dep_crate_name) -> toml dependency line`
    let mut consumer_deps: BTreeMap<(String, String, String), String> = BTreeMap::new();
    let mut touched_crates: BTreeSet<String> = BTreeSet::new();
    let mut replaced_spans_by_file: BTreeMap<SourceKey, Vec<(usize, usize)>> = BTreeMap::new();
    let mut rewritten_functions = 0usize;
    let mut adopted_drift_functions = 0usize;
    let mut inlined_wrappers = 0usize;
    let mut consolidated_classes = 0usize;

    // Pass 2: emit consumer edits (inlining & deleting safe private wrappers when
    // `plan.inline_private` is enabled, failing closed back to body delegation otherwise).
    for bundle in &active_bundles {
        let cls = bundle.cls;
        consolidated_classes += 1;
        let is_external = cls.external_crate_name.is_some();
        let target_crate_name = cls.external_crate_name.as_deref().unwrap_or(shared_name);
        let target_crate_ident = match &cls.external_crate_name {
            Some(ext) => ext.replace('-', "_"),
            None => shared_ident.clone(),
        };

        if !is_external {
            active_local_repos.insert(cls.repo.clone());
            if !cls.reused_existing {
                let fn_src = match (&cls.factored_from, &cls.unfactored_fn_src) {
                    (Some(target), Some(unfactored))
                        if !available_fns_by_repo
                            .get(&cls.repo)
                            .is_some_and(|avail| avail.contains(target)) =>
                    {
                        unfactored.clone()
                    }
                    _ => cls.canonical_fn_src.clone(),
                };
                new_lib_fns_by_repo
                    .entry(cls.repo.clone())
                    .or_default()
                    .push((cls.canonical_name.clone(), fn_src));
            }

            // Collect drift witnesses for `#![no_std]` `witness_tests` when enabled.
            if plan.emit_witness_tests && cls.signature_key == "(&str) -> Bool" {
                let explicit = drift_witnesses
                    .get(&cls.algo_hash)
                    .filter(|w| !w.is_empty());
                if let Some(witnesses) = explicit {
                    let set = witness_assertions_by_repo
                        .entry(cls.repo.clone())
                        .or_default();
                    for w in witnesses {
                        set.insert((cls.canonical_name.clone(), w.clone()));
                    }
                } else if bundle.members.iter().any(|spec| spec.member.adopted_drift) {
                    let eval_src = cls
                        .unfactored_fn_src
                        .as_deref()
                        .unwrap_or(&cls.canonical_fn_src);
                    if let Some(fallback_witness) = synthesize_fallback_str_witness(eval_src) {
                        witness_assertions_by_repo
                            .entry(cls.repo.clone())
                            .or_default()
                            .insert((cls.canonical_name.clone(), fallback_witness));
                    }
                }
            }
        }

        let left_path = match &cls.external_crate_name {
            Some(ext) => format!("crates/{ext}/src/lib.rs"),
            None => shared_lib_path.clone(),
        };

        for spec in &bundle.members {
            let m = &spec.member;
            if !m.adopted_drift && !m.lean_proof.is_empty() {
                verified_matches_by_repo
                    .entry(cls.repo.clone())
                    .or_default()
                    .push(AlgoEquivalenceMatch {
                        left_repo: cls.repo.clone(),
                        left_path: left_path.clone(),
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

            let file_key = (m.repo.clone(), m.path.clone());
            let Some(src) = sources.get(&file_key) else {
                continue;
            };
            let Ok(file) = syn::parse_file(src) else {
                continue;
            };

            let mut inlined_ok = false;
            if plan.inline_private
                && let Some(inline_plan) = plan_private_wrapper_inline(
                    src,
                    &file,
                    &m.symbol,
                    m.line,
                    &target_crate_ident,
                    m.param_names.len(),
                )
            {
                let other_spans = all_replaced_fn_spans
                    .get(&file_key)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let mut candidate_edits = Vec::new();
                let mut has_conflict =
                    span_overlaps_existing(inline_plan.fn_delete, &edits, &m.repo, &m.path);
                if !has_conflict {
                    candidate_edits.push(FileEdit {
                        repo: m.repo.clone(),
                        path: m.path.clone(),
                        kind: FileEditKind::ReplaceSpan,
                        start_byte: inline_plan.fn_delete.0,
                        end_byte: inline_plan.fn_delete.1,
                        replacement: String::new(),
                        description: format!(
                            "Inline and delete private wrapper `{}` (replaced by `{target_crate_ident}::{}`)",
                            m.symbol, cls.canonical_name
                        ),
                    });
                    for (start, end) in inline_plan.use_deletions {
                        if span_overlaps_existing((start, end), &edits, &m.repo, &m.path)
                            || span_overlaps_existing(
                                (start, end),
                                &candidate_edits,
                                &m.repo,
                                &m.path,
                            )
                        {
                            has_conflict = true;
                            break;
                        }
                        candidate_edits.push(FileEdit {
                            repo: m.repo.clone(),
                            path: m.path.clone(),
                            kind: FileEditKind::ReplaceSpan,
                            start_byte: start,
                            end_byte: end,
                            replacement: String::new(),
                            description: format!(
                                "Remove `use super::{}` after inlining private wrapper",
                                m.symbol
                            ),
                        });
                    }
                }
                if !has_conflict {
                    let target_path = format!("{target_crate_ident}::{}", cls.canonical_name);
                    for (start, end) in inline_plan.call_replacements {
                        // Call sites inside another consolidated function in the same file will
                        // be removed when that enclosing function is delegated/deleted.
                        let inside_other_fn = other_spans
                            .iter()
                            .any(|&(fs, fe)| (fs, fe) != spec.fn_span && fs <= start && end <= fe);
                        if inside_other_fn {
                            continue;
                        }
                        if span_overlaps_existing((start, end), &edits, &m.repo, &m.path)
                            || span_overlaps_existing(
                                (start, end),
                                &candidate_edits,
                                &m.repo,
                                &m.path,
                            )
                        {
                            has_conflict = true;
                            break;
                        }
                        candidate_edits.push(FileEdit {
                            repo: m.repo.clone(),
                            path: m.path.clone(),
                            kind: FileEditKind::ReplaceSpan,
                            start_byte: start,
                            end_byte: end,
                            replacement: target_path.clone(),
                            description: format!(
                                "Inline direct call `{}` to `{target_path}`",
                                m.symbol
                            ),
                        });
                    }
                }
                if !has_conflict {
                    let mut preview_refs: Vec<&FileEdit> = edits
                        .iter()
                        .filter(|e| e.repo == m.repo && e.path == m.path)
                        .collect();
                    preview_refs.extend(candidate_edits.iter());
                    if apply_file_edits(Some(src), &preview_refs)
                        .ok()
                        .and_then(|updated| syn::parse_file(&updated).ok())
                        .is_some()
                    {
                        edits.extend(candidate_edits);
                        inlined_wrappers += 1;
                        inlined_ok = true;
                    }
                }
            }

            if !inlined_ok {
                let (start_byte, end_byte) = spec.body_span;
                let indent = line_indent_at_offset(src, start_byte);
                let call_args = m.param_names.join(", ");
                let replacement = format!(
                    "{{\n{indent}    {target_crate_ident}::{}({call_args})\n{indent}}}",
                    cls.canonical_name
                );
                edits.push(FileEdit {
                    repo: m.repo.clone(),
                    path: m.path.clone(),
                    kind: FileEditKind::ReplaceSpan,
                    start_byte,
                    end_byte,
                    replacement,
                    description: if m.adopted_drift {
                        format!(
                            "Fix semantic drift in `{}` by delegating to `{target_crate_ident}::{}`",
                            m.symbol, cls.canonical_name
                        )
                    } else {
                        format!(
                            "Delegate Lean-verified `{}` to `{target_crate_ident}::{}`",
                            m.symbol, cls.canonical_name
                        )
                    },
                });
            }

            rewritten_functions += 1;
            if m.adopted_drift {
                adopted_drift_functions += 1;
            }
            replaced_spans_by_file
                .entry(file_key)
                .or_default()
                .push(spec.body_span);
            touched_crates.insert(m.crate_name.clone());

            if is_external {
                let dep_spec = cls.external_dep_spec.as_deref().unwrap_or("").trim();
                if !dep_spec.is_empty() {
                    consumer_deps.insert(
                        (
                            cls.repo.clone(),
                            m.manifest_path.clone(),
                            target_crate_name.to_owned(),
                        ),
                        format!("{target_crate_name} = {dep_spec}"),
                    );
                }
            } else if let Some(krate) = workspace.crate_for_file(&cls.repo, &m.manifest_path) {
                let rel = relative_path_to_shared_crate(&krate.root_prefix, &member_dir);
                consumer_deps.insert(
                    (
                        cls.repo.clone(),
                        m.manifest_path.clone(),
                        shared_name.clone(),
                    ),
                    format!("{shared_name} = {{ path = \"{rel}\" }}"),
                );
            }
        }
    }

    // Scaffold or incrementally update the `#![no_std]` zero-dependency shared crate,
    // witness regression tests, and persistent Lean 4 proof certificates for each local repo.
    let mut proof_cert_path: Option<String> = None;
    let mut emitted_witness_tests = 0usize;

    for repo in &active_local_repos {
        let cargo_toml_path = format!("{member_dir}/Cargo.toml");
        let lib_rs_path = format!("{member_dir}/src/lib.rs");
        let cert_rel_path = format!("{member_dir}/proofs/EquivCerts.lean");
        let crate_exists = manifests.contains_key(&(repo.clone(), cargo_toml_path.clone()))
            || sources.contains_key(&(repo.clone(), lib_rs_path.clone()));
        let new_fns = new_lib_fns_by_repo
            .get(repo)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let witness_assertions = witness_assertions_by_repo.get(repo);
        let witness_mod_src = witness_assertions.filter(|s| !s.is_empty()).map(|set| {
            emitted_witness_tests += set.len();
            let empty_names = BTreeSet::new();
            let existing_names = existing_all_names_by_repo.get(repo).unwrap_or(&empty_names);
            let mod_name = choose_witness_tests_mod_name(existing_names);
            render_witness_tests_module(&mod_name, set)
        });

        let mut creating_crate = false;
        if crate_exists {
            if !plan.into_existing_crate {
                return Err(format!(
                    "shared crate directory `{member_dir}/` already exists in `{repo}`; choose a fresh `--shared-crate-name`"
                ));
            }
            for (fn_name, fn_src) in new_fns {
                edits.push(FileEdit {
                    repo: repo.clone(),
                    path: lib_rs_path.clone(),
                    kind: FileEditKind::CreateOrAppendFile,
                    start_byte: 0,
                    end_byte: 0,
                    replacement: format!("{fn_src}\n"),
                    description: format!(
                        "Append Lean-verified canonical helper `{fn_name}` to `{lib_rs_path}`"
                    ),
                });
            }
            if let Some(wmod) = &witness_mod_src {
                edits.push(FileEdit {
                    repo: repo.clone(),
                    path: lib_rs_path.clone(),
                    kind: FileEditKind::CreateOrAppendFile,
                    start_byte: 0,
                    end_byte: 0,
                    replacement: wmod.clone(),
                    description: format!(
                        "Append `#![no_std]` drift witness regression tests to `{lib_rs_path}`"
                    ),
                });
            }
            if !new_fns.is_empty() || witness_mod_src.is_some() {
                touched_crates.insert(shared_name.clone());
            }
        } else if !new_fns.is_empty() {
            creating_crate = true;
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
                .ok_or_else(|| {
                    format!("root `Cargo.toml` in `{repo}` is not a Cargo `[workspace]`")
                })?;
            let ws_pkg = workspace_table
                .get("package")
                .and_then(toml::Value::as_table);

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
            for (_, fn_src) in new_fns {
                let _ = writeln!(lib_rs, "\n{fn_src}");
            }
            if let Some(wmod) = &witness_mod_src {
                let _ = write!(lib_rs, "\n{wmod}");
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
                    new_fns.len()
                ),
            });

            if let Some(ws_edit) =
                workspace_member_edit(repo, root_manifest, workspace_table, &member_dir)?
            {
                edits.push(ws_edit);
            }
            touched_crates.insert(shared_name.clone());
        }

        // Emit persistent Lean 4 equivalence proof certificate bundle when enabled and at least
        // one Lean-verified member was consolidated in this repo.
        if plan.emit_proof_cert
            && let Some(matches) = verified_matches_by_repo.get(repo)
            && !matches.is_empty()
        {
            let bundle_src = synthesize_lean_equiv_bundle(matches);
            check_lean_proof_soundness_tokens(&bundle_src)?;
            let existing_cert = sources.get(&(repo.clone(), cert_rel_path.clone()));
            if creating_crate || existing_cert.is_none() {
                edits.push(FileEdit {
                    repo: repo.clone(),
                    path: cert_rel_path.clone(),
                    kind: FileEditKind::CreateFile,
                    start_byte: 0,
                    end_byte: 0,
                    replacement: bundle_src,
                    description: format!(
                        "Create persistent Lean 4 equivalence certificate `{cert_rel_path}` ({} proof(s))",
                        matches.len()
                    ),
                });
            } else if let Some(prev_cert) = existing_cert {
                let append_src = prepare_appended_lean_bundle(prev_cert, &bundle_src)?;
                edits.push(FileEdit {
                    repo: repo.clone(),
                    path: cert_rel_path.clone(),
                    kind: FileEditKind::CreateOrAppendFile,
                    start_byte: 0,
                    end_byte: 0,
                    replacement: append_src,
                    description: format!(
                        "Append {} Lean 4 equivalence proof(s) to `{cert_rel_path}`",
                        matches.len()
                    ),
                });
            }
            proof_cert_path = Some(cert_rel_path);
        }
    }

    // Wire dependencies into every consumer crate's `Cargo.toml` that does not already
    // declare a dependency on the target shared/external crate.
    for ((repo, manifest_path, dep_name), entry) in consumer_deps {
        if manifests
            .get(&(repo.clone(), manifest_path.clone()))
            .is_some_and(|m| manifest_declares_dependency(m, &dep_name))
        {
            continue;
        }
        edits.push(FileEdit {
            repo,
            path: manifest_path.clone(),
            kind: FileEditKind::EnsureDependency,
            start_byte: 0,
            end_byte: 0,
            replacement: entry,
            description: format!("Add `{dep_name}` dependency to `{manifest_path}`"),
        });
    }

    // Prune dead private `const`s / single-leaf `use` imports and `#[cfg(test)]`-gate
    // test-only private `const`s left behind by delegation or private wrapper inlining.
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
        inlined_wrappers,
        pruned_dead_items,
        touched_crates: touched_crates.into_iter().collect(),
        edits,
        unified_diff,
        proof_cert_path,
        emitted_witness_tests,
        synthesized_base_helpers,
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

    fn apply_for_path(edits: &[FileEdit], repo: &str, path: &str, orig: Option<&str>) -> String {
        let matching: Vec<&FileEdit> = edits
            .iter()
            .filter(|e| e.repo == repo && e.path == path)
            .collect();
        apply_file_edits(orig, &matching).unwrap()
    }

    fn make_workspace_manifests(crate_names: &[&str]) -> BTreeMap<SourceKey, String> {
        let mut manifests = BTreeMap::new();
        let members_toml: String = crate_names
            .iter()
            .map(|c| format!("  \"crates/{c}\",\n"))
            .collect();
        manifests.insert(
            ("ws".to_owned(), "Cargo.toml".to_owned()),
            format!(
                "[workspace]\nresolver = \"2\"\nmembers = [\n{members_toml}]\n\n[workspace.package]\nversion = \"0.1.0\"\nedition = \"2024\"\nlicense = \"MIT\"\n"
            ),
        );
        for &c in crate_names {
            manifests.insert(
                ("ws".to_owned(), format!("crates/{c}/Cargo.toml")),
                format!(
                    "[package]\nname = \"{c}\"\nversion.workspace = true\nedition.workspace = true\n\n[dependencies]\n"
                ),
            );
        }
        manifests
    }

    #[test]
    fn inlines_private_wrappers_including_cfg_tests_and_fails_closed_on_hazards() {
        let manifests = make_workspace_manifests(&["a", "b", "c", "d"]);
        let mut sources = BTreeMap::new();
        // Crate `a`: private wrapper + direct calls in lib AND `#[cfg(test)] mod tests` + test-only const.
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "const HEX_LEN: usize = 64;\n",
                "\n",
                "fn is_hex64(value: &str) -> bool {\n",
                "    value.len() == HEX_LEN && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
                "\n",
                "pub fn check_a(s: &str) -> usize {\n",
                "    if is_hex64(s) { 1 } else { 0 }\n",
                "}\n",
                "\n",
                "#[cfg(test)]\n",
                "mod tests {\n",
                "    use super::*;\n",
                "\n",
                "    #[test]\n",
                "    fn checks_digest() {\n",
                "        assert!(is_hex64(\"a\"));\n",
                "        assert!(!super::is_hex64(\"BAD\"));\n",
                "        assert_eq!(HEX_LEN, 64);\n",
                "    }\n",
                "}\n",
            )
            .to_owned(),
        );
        // Crate `b`: private wrapper passed indirectly as a fn pointer -> MUST fail closed to body delegation.
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "fn check_hex(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
                "\n",
                "pub fn all_valid(items: &[&str]) -> bool {\n",
                "    items.iter().copied().all(check_hex)\n",
                "}\n",
            )
            .to_owned(),
        );
        // Crate `c`: private wrapper shadowed in a caller -> MUST fail closed to body delegation.
        sources.insert(
            ("ws".to_owned(), "crates/c/src/lib.rs".to_owned()),
            concat!(
                "fn check_shadowed(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
                "\n",
                "pub fn shadowed_caller(s: &str) -> bool {\n",
                "    let check_shadowed = |x: &str| x.is_empty();\n",
                "    check_shadowed(s)\n",
                "}\n",
            )
            .to_owned(),
        );
        // Crate `d`: public fn -> MUST stay as delegating wrapper, never deleted.
        sources.insert(
            ("ws".to_owned(), "crates/d/src/lib.rs".to_owned()),
            concat!(
                "pub fn valid_digest(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );

        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            inline_private: true,
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        assert_eq!(plan.classes.len(), 1);
        let cls = &plan.classes[0];
        let canon = &cls.canonical_name;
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
        assert_eq!(built.rewritten_functions, 4);
        assert_eq!(
            built.inlined_wrappers, 1,
            "only crate `a`'s safe private wrapper should be inlined & deleted"
        );

        let updated_a = apply_for_path(
            &built.edits,
            "ws",
            "crates/a/src/lib.rs",
            sources
                .get(&("ws".to_owned(), "crates/a/src/lib.rs".to_owned()))
                .map(String::as_str),
        );
        syn::parse_file(&updated_a).expect("inlined crate `a` parses cleanly");
        assert!(
            !updated_a.contains("fn is_hex64"),
            "private wrapper should be deleted:\n{updated_a}"
        );
        assert!(
            updated_a.contains(&format!("digest_core::{canon}(s)")),
            "lib call site should be rewritten:\n{updated_a}"
        );
        assert!(
            updated_a.contains(&format!("assert!(digest_core::{canon}(\"a\"));")),
            "mod tests bare call inside assert! should be rewritten:\n{updated_a}"
        );
        assert!(
            updated_a.contains(&format!("assert!(!digest_core::{canon}(\"BAD\"));")),
            "mod tests super:: call inside assert! should be rewritten:\n{updated_a}"
        );
        assert!(
            updated_a.contains("#[cfg(test)]\nconst HEX_LEN: usize = 64;\n"),
            "test-only private const should be #[cfg(test)]-gated:\n{updated_a}"
        );

        let updated_b = apply_for_path(
            &built.edits,
            "ws",
            "crates/b/src/lib.rs",
            sources
                .get(&("ws".to_owned(), "crates/b/src/lib.rs".to_owned()))
                .map(String::as_str),
        );
        syn::parse_file(&updated_b).expect("delegated crate `b` parses cleanly");
        assert!(
            updated_b.contains("fn check_hex(v: &str) -> bool"),
            "fn-pointer private wrapper must fail closed to body delegation:\n{updated_b}"
        );
        assert!(
            updated_b.contains(&format!("digest_core::{canon}(v)")),
            "{updated_b}"
        );

        let updated_c = apply_for_path(
            &built.edits,
            "ws",
            "crates/c/src/lib.rs",
            sources
                .get(&("ws".to_owned(), "crates/c/src/lib.rs".to_owned()))
                .map(String::as_str),
        );
        syn::parse_file(&updated_c).expect("delegated crate `c` parses cleanly");
        assert!(
            updated_c.contains("fn check_shadowed(v: &str) -> bool"),
            "shadowed private wrapper must fail closed to body delegation:\n{updated_c}"
        );

        let updated_d = apply_for_path(
            &built.edits,
            "ws",
            "crates/d/src/lib.rs",
            sources
                .get(&("ws".to_owned(), "crates/d/src/lib.rs".to_owned()))
                .map(String::as_str),
        );
        syn::parse_file(&updated_d).expect("delegated crate `d` parses cleanly");
        assert!(
            updated_d.contains("pub fn valid_digest(v: &str) -> bool"),
            "pub fn must never be deleted:\n{updated_d}"
        );
    }

    #[test]
    fn private_wrapper_inline_fails_closed_on_wrong_arity_call() {
        let manifests = make_workspace_manifests(&["a", "b"]);
        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "fn check_hex(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
                "pub fn bad_caller(s: &str) -> bool {\n",
                "    check_hex(s, 1)\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn valid_digest(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );
        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            inline_private: true,
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        let verified: BTreeSet<String> = plan
            .classes
            .iter()
            .flat_map(|c| c.members.iter().map(|m| m.id.clone()))
            .collect();
        let built = build_algo_consolidation_edits(
            &plan,
            &verified,
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap();
        assert_eq!(
            built.inlined_wrappers, 0,
            "wrong-arity call must fail closed"
        );
        let updated_a = apply_for_path(
            &built.edits,
            "ws",
            "crates/a/src/lib.rs",
            sources
                .get(&("ws".to_owned(), "crates/a/src/lib.rs".to_owned()))
                .map(String::as_str),
        );
        assert!(
            updated_a.contains("fn check_hex(v: &str) -> bool"),
            "{updated_a}"
        );
    }

    #[test]
    fn incremental_into_existing_crate_reuses_existing_helpers_and_appends_new_ones() {
        let mut manifests = make_workspace_manifests(&["digest-core", "a", "b"]);
        // Crate `a` already declares `digest-core = { workspace = true }` so `EnsureDependency`
        // must not conflict with it.
        manifests.insert(
            ("ws".to_owned(), "crates/a/Cargo.toml".to_owned()),
            "[package]\nname = \"a\"\nversion.workspace = true\nedition.workspace = true\n\n[dependencies]\ndigest-core = { workspace = true }\n".to_owned(),
        );

        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/digest-core/src/lib.rs".to_owned()),
            concat!(
                "#![no_std]\n",
                "#![forbid(unsafe_code)]\n",
                "\n",
                "pub fn existing_hex64(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
            )
            .to_owned(),
        );
        // Crate `a`: 1 duplicate of `existing_hex64` (1 in shared + 1 outside = 2 total!),
        // plus 1 copy of a brand-new `is_hex32` helper.
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_blake3_digest(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
                "\n",
                "pub fn is_hex32(s: &str) -> bool {\n",
                "    s.len() == 32 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
            )
            .to_owned(),
        );
        // Crate `b`: 2nd copy of the brand-new `is_hex32` helper.
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn valid_short_hex(v: &str) -> bool {\n",
                "    v.len() == 32 && v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );

        // With `into_existing_crate = false`, building edits against an existing crate errors.
        let cfg_strict = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            into_existing_crate: false,
            ..AlgoConsolidateConfig::default()
        };
        let strict_plan = plan_algo_consolidation(&sources, &manifests, &cfg_strict).unwrap();
        let strict_verified: BTreeSet<String> = strict_plan
            .classes
            .iter()
            .flat_map(|c| c.members.iter().map(|m| m.id.clone()))
            .collect();
        let err = build_algo_consolidation_edits(
            &strict_plan,
            &strict_verified,
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap_err();
        assert!(err.contains("already exists"), "{err}");

        // With `into_existing_crate = true`, reuses `existing_hex64` (even with 1 outside dup!)
        // and appends ONLY the new `is_hex32` helper via `CreateOrAppendFile`.
        let cfg_inc = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            into_existing_crate: true,
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg_inc).unwrap();
        assert_eq!(plan.classes.len(), 2, "{plan:#?}");
        let reused = plan
            .classes
            .iter()
            .find(|c| c.canonical_name == "existing_hex64")
            .expect("must reuse `existing_hex64`");
        assert!(reused.reused_existing);
        assert_eq!(reused.members.len(), 1);
        assert_eq!(reused.members[0].symbol, "is_blake3_digest");

        let new_cls = plan
            .classes
            .iter()
            .find(|c| !c.reused_existing)
            .expect("must plan new 32-char hex helper");
        assert_eq!(new_cls.members.len(), 2);

        let verified: BTreeSet<String> = plan
            .classes
            .iter()
            .flat_map(|c| c.members.iter().map(|m| m.id.clone()))
            .collect();
        let built = build_algo_consolidation_edits(
            &plan,
            &verified,
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap();

        assert_eq!(built.consolidated_classes, 2);
        assert_eq!(built.rewritten_functions, 3);
        assert_eq!(
            built.proof_cert_path.as_deref(),
            Some("crates/digest-core/proofs/EquivCerts.lean")
        );
        assert!(
            built
                .edits
                .iter()
                .filter(|e| e.path != "crates/digest-core/proofs/EquivCerts.lean")
                .all(|e| e.kind != FileEditKind::CreateFile),
            "incremental mode must not emit CreateFile edits for crate sources/manifests: {:#?}",
            built.edits
        );
        assert!(
            built
                .edits
                .iter()
                .all(|e| e.path != "Cargo.toml" && e.path != "crates/digest-core/Cargo.toml"),
            "incremental mode must not touch root or shared Cargo.toml: {:#?}",
            built.edits
        );
        let append_edits: Vec<&FileEdit> = built
            .edits
            .iter()
            .filter(|e| {
                e.path == "crates/digest-core/src/lib.rs"
                    && e.kind == FileEditKind::CreateOrAppendFile
            })
            .collect();
        assert_eq!(append_edits.len(), 1, "{append_edits:#?}");

        let updated_shared = apply_for_path(
            &built.edits,
            "ws",
            "crates/digest-core/src/lib.rs",
            sources
                .get(&("ws".to_owned(), "crates/digest-core/src/lib.rs".to_owned()))
                .map(String::as_str),
        );
        syn::parse_file(&updated_shared).expect("incrementally updated shared lib.rs parses");
        assert_eq!(
            updated_shared.matches("pub fn existing_hex64").count(),
            1,
            "existing helper must not be duplicated:\n{updated_shared}"
        );
        assert!(
            updated_shared.contains(&format!("pub fn {}", new_cls.canonical_name)),
            "new helper should be appended:\n{updated_shared}"
        );

        let updated_a = apply_for_path(
            &built.edits,
            "ws",
            "crates/a/src/lib.rs",
            sources
                .get(&("ws".to_owned(), "crates/a/src/lib.rs".to_owned()))
                .map(String::as_str),
        );
        assert!(
            updated_a.contains("digest_core::existing_hex64(s)"),
            "{updated_a}"
        );
    }

    #[test]
    fn hierarchical_factoring_rewrites_specializations_and_refinements_with_proofs() {
        let manifests = make_workspace_manifests(&["a", "b"]);
        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_lower_hex(v: &str, len: usize) -> bool {\n",
                "    v.len() == len && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
                "\n",
                "pub fn valid_digest(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
                "\n",
                "pub fn digest(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) && v.bytes().any(|b| b != b'0')\n",
                "}\n",
                "\n",
                "pub fn is_ref(s: &str, prefix: &str) -> bool {\n",
                "    s.strip_prefix(prefix).is_some_and(|rest| rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))\n",
                "}\n",
                "\n",
                "pub fn is_canonical_digest(s: &str) -> bool {\n",
                "    s.strip_prefix(\"b3:\").is_some_and(|rest| rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_lower_hex(s: &str, n: usize) -> bool {\n",
                "    s.len() == n && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
                "\n",
                "pub fn valid_digest(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
                "\n",
                "pub fn digest(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) && s.bytes().any(|c| c != b'0')\n",
                "}\n",
                "\n",
                "pub fn is_ref(val: &str, pfx: &str) -> bool {\n",
                "    val.strip_prefix(pfx).is_some_and(|r| r.len() == 64 && r.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)))\n",
                "}\n",
                "\n",
                "pub fn is_canonical_digest(val: &str) -> bool {\n",
                "    val.strip_prefix(\"b3:\").is_some_and(|r| r.len() == 64 && r.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)))\n",
                "}\n",
            )
            .to_owned(),
        );

        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            factor_shared_crate: true,
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        assert_eq!(plan.classes.len(), 5, "{plan:#?}");

        let by_name: BTreeMap<&str, &ConsolidationClass> = plan
            .classes
            .iter()
            .map(|c| (c.canonical_name.as_str(), c))
            .collect();

        // (a) `valid_digest(v)` -> `is_lower_hex(v, 64)`
        let vd = by_name["valid_digest"];
        assert_eq!(vd.factored_from.as_deref(), Some("is_lower_hex"));
        assert!(
            vd.canonical_fn_src.contains("is_lower_hex(") && vd.canonical_fn_src.contains(", 64)"),
            "{}",
            vd.canonical_fn_src
        );

        // (b) `digest(v)` -> `valid_digest(v) && v.bytes().any(|b| b != b'0')`
        let dg = by_name["digest"];
        assert_eq!(dg.factored_from.as_deref(), Some("valid_digest"));
        assert!(
            dg.canonical_fn_src.contains("valid_digest(")
                && dg.canonical_fn_src.contains("bytes().any(|b| b != b'0')"),
            "{}",
            dg.canonical_fn_src
        );

        // (c) `is_canonical_digest(s)` -> `is_ref(s, "b3:")`
        let cd = by_name["is_canonical_digest"];
        assert_eq!(cd.factored_from.as_deref(), Some("is_ref"));
        assert!(
            cd.canonical_fn_src.contains("is_ref(") && cd.canonical_fn_src.contains("\"b3:\")"),
            "{}",
            cd.canonical_fn_src
        );

        // Every synthesized Lean proof across all 5 classes is sound (zero sorry/axiom).
        for cls in &plan.classes {
            for m in &cls.members {
                assert!(
                    check_lean_proof_soundness_tokens(&m.lean_proof).is_ok(),
                    "unsound proof for {}:\n{}",
                    m.id,
                    m.lean_proof
                );
            }
        }

        // Full verification emits all factored functions cleanly in `crates/digest-core/src/lib.rs`.
        let all_verified: BTreeSet<String> = plan
            .classes
            .iter()
            .flat_map(|c| c.members.iter().map(|m| m.id.clone()))
            .collect();
        let built = build_algo_consolidation_edits(
            &plan,
            &all_verified,
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap();
        let shared_lib = apply_for_path(&built.edits, "ws", "crates/digest-core/src/lib.rs", None);
        syn::parse_file(&shared_lib).expect("factored shared lib.rs parses cleanly");
        assert!(shared_lib.contains("is_lower_hex(v, 64)"), "{shared_lib}");
        assert!(
            shared_lib.contains("valid_digest(v) && v.bytes().any(|b| b != b'0')"),
            "{shared_lib}"
        );
        assert!(
            shared_lib.contains("is_ref(val, \"b3:\")")
                || shared_lib.contains("is_ref(s, \"b3:\")"),
            "{shared_lib}"
        );

        // Partial verification: verifying ONLY `valid_digest` (without `is_lower_hex`) falls back
        // to `valid_digest`'s self-contained unfactored body so `lib.rs` has no dangling call!
        let only_vd: BTreeSet<String> = vd.members.iter().map(|m| m.id.clone()).collect();
        let partial =
            build_algo_consolidation_edits(&plan, &only_vd, &BTreeMap::new(), &sources, &manifests)
                .unwrap();
        let partial_lib =
            apply_for_path(&partial.edits, "ws", "crates/digest-core/src/lib.rs", None);
        syn::parse_file(&partial_lib).expect("partial fallback lib.rs parses cleanly");
        assert!(
            !partial_lib.contains("is_lower_hex("),
            "partial verification must fall back to unfactored body:\n{partial_lib}"
        );

        // Disabling `factor_shared_crate` leaves all 5 functions unfactored.
        let cfg_no_factor = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            factor_shared_crate: false,
            ..AlgoConsolidateConfig::default()
        };
        let unfactored_plan =
            plan_algo_consolidation(&sources, &manifests, &cfg_no_factor).unwrap();
        assert!(
            unfactored_plan
                .classes
                .iter()
                .all(|c| c.factored_from.is_none())
        );
    }

    #[test]
    fn hierarchical_factoring_fails_closed_when_not_equivalent() {
        let manifests = make_workspace_manifests(&["a", "b"]);
        let mut sources = BTreeMap::new();
        // `is_any_hex` allows uppercase hex; `valid_digest` requires lowercase hex -> NOT equivalent!
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_any_hex(v: &str, len: usize) -> bool {\n",
                "    v.len() == len && v.bytes().all(|b| b.is_ascii_hexdigit())\n",
                "}\n",
                "\n",
                "pub fn valid_digest(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_any_hex(s: &str, n: usize) -> bool {\n",
                "    s.len() == n && s.bytes().all(|c| c.is_ascii_hexdigit())\n",
                "}\n",
                "\n",
                "pub fn valid_digest(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );

        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            factor_shared_crate: true,
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        assert_eq!(plan.classes.len(), 2);
        assert!(
            plan.classes.iter().all(|c| c.factored_from.is_none()),
            "non-equivalent functions must NEVER be factored: {plan:#?}"
        );
    }

    #[test]
    fn emits_persistent_proof_cert_and_witness_tests_fresh_and_incremental() {
        let manifests = make_workspace_manifests(&["a", "b", "c"]);
        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_blake3_hex(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_blake3_hex(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );
        // Crate `c` has a drifted (strictly weaker) copy allowing uppercase hex.
        sources.insert(
            ("ws".to_owned(), "crates/c/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_blake3_hex(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit())\n",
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
        assert!(plan.emit_proof_cert);
        assert!(plan.emit_witness_tests);
        let cls = &plan.classes[0];
        let verified: BTreeSet<String> = cls.members.iter().map(|m| m.id.clone()).collect();

        // 1. Fresh crate with explicit drift witnesses (unsorted + duplicated to test sorting/dedup).
        let w_upper = "C".repeat(64);
        let w_short = "abc".to_owned();
        let mut witnesses = BTreeMap::new();
        witnesses.insert(
            cls.algo_hash.clone(),
            vec![w_upper.clone(), w_short.clone(), w_upper.clone()],
        );
        let built = build_algo_consolidation_edits_with_witnesses(
            &plan,
            &verified,
            &BTreeMap::new(),
            &witnesses,
            &sources,
            &manifests,
        )
        .unwrap();

        assert_eq!(
            built.proof_cert_path.as_deref(),
            Some("crates/digest-core/proofs/EquivCerts.lean")
        );
        assert_eq!(built.emitted_witness_tests, 2);

        let cert_edit = built
            .edits
            .iter()
            .find(|e| e.path == "crates/digest-core/proofs/EquivCerts.lean")
            .expect("must emit EquivCerts.lean");
        assert_eq!(cert_edit.kind, FileEditKind::CreateFile);
        assert!(
            check_lean_proof_soundness_tokens(&cert_edit.replacement).is_ok(),
            "EquivCerts.lean must contain zero sorry/axiom:\n{}",
            cert_edit.replacement
        );
        assert!(
            cert_edit.replacement.contains("namespace VeinEquiv_001_"),
            "{}",
            cert_edit.replacement
        );
        assert!(
            cert_edit.replacement.contains("namespace VeinEquiv_002_"),
            "{}",
            cert_edit.replacement
        );

        let shared_lib = apply_for_path(&built.edits, "ws", "crates/digest-core/src/lib.rs", None);
        syn::parse_file(&shared_lib).expect("shared lib.rs with witness_tests must parse");
        assert!(shared_lib.contains("#![no_std]"), "{shared_lib}");
        assert!(shared_lib.contains("mod witness_tests"), "{shared_lib}");
        assert!(
            shared_lib.contains("fn rejects_drifted_witnesses()"),
            "{shared_lib}"
        );
        let pos_short = shared_lib
            .find(&format!("assert!(!{}({w_short:?}));", cls.canonical_name))
            .expect("short witness assertion present");
        let pos_upper = shared_lib
            .find(&format!("assert!(!{}({w_upper:?}));", cls.canonical_name))
            .expect("upper witness assertion present");
        assert!(
            pos_upper < pos_short,
            "witness assertions must be sorted deterministically:\n{shared_lib}"
        );

        // 2. Adopted drift class with NO explicit `drift_witnesses` still synthesizes a guaranteed-rejected witness.
        let mut adopted_drift = BTreeMap::new();
        adopted_drift.insert(
            cls.algo_hash.clone(),
            vec![DriftSite {
                repo: "ws".to_owned(),
                path: "crates/c/src/lib.rs".to_owned(),
                symbol: "is_blake3_hex".to_owned(),
                line: 1,
            }],
        );
        let built_adopted =
            build_algo_consolidation_edits(&plan, &verified, &adopted_drift, &sources, &manifests)
                .unwrap();
        assert_eq!(built_adopted.adopted_drift_functions, 1);
        assert_eq!(built_adopted.emitted_witness_tests, 1);
        let adopted_lib = apply_for_path(
            &built_adopted.edits,
            "ws",
            "crates/digest-core/src/lib.rs",
            None,
        );
        syn::parse_file(&adopted_lib).expect("adopted drift lib.rs parses");
        assert!(
            adopted_lib.contains(&format!(
                "assert!(!{}({:?}));",
                cls.canonical_name,
                "A".repeat(64)
            )),
            "auto-synthesized fallback witness should reject 64-char uppercase hex:\n{adopted_lib}"
        );

        // 3. Incremental update when `EquivCerts.lean` already exists appends via `CreateOrAppendFile`
        //    without duplicating `import` lines or colliding namespaces.
        let mut inc_manifests = make_workspace_manifests(&["digest-core", "a", "b"]);
        inc_manifests.insert(
            ("ws".to_owned(), "crates/a/Cargo.toml".to_owned()),
            "[package]\nname = \"a\"\nversion.workspace = true\nedition.workspace = true\n\n[dependencies]\ndigest-core = { workspace = true }\n".to_owned(),
        );
        let mut inc_sources = BTreeMap::new();
        inc_sources.insert(
            ("ws".to_owned(), "crates/digest-core/src/lib.rs".to_owned()),
            "#![no_std]\n#![forbid(unsafe_code)]\n\npub fn existing_hex64(v: &str) -> bool {\n    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n}\n".to_owned(),
        );
        inc_sources.insert(
            (
                "ws".to_owned(),
                "crates/digest-core/proofs/EquivCerts.lean".to_owned(),
            ),
            cert_edit.replacement.clone(),
        );
        inc_sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            "pub fn is_blake3_hex(v: &str) -> bool {\n    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n}\n".to_owned(),
        );
        let inc_cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            into_existing_crate: true,
            ..AlgoConsolidateConfig::default()
        };
        let inc_plan = plan_algo_consolidation(&inc_sources, &inc_manifests, &inc_cfg).unwrap();
        let inc_verified: BTreeSet<String> = inc_plan
            .classes
            .iter()
            .flat_map(|c| c.members.iter().map(|m| m.id.clone()))
            .collect();
        let inc_built = build_algo_consolidation_edits(
            &inc_plan,
            &inc_verified,
            &BTreeMap::new(),
            &inc_sources,
            &inc_manifests,
        )
        .unwrap();
        let inc_cert_edit = inc_built
            .edits
            .iter()
            .find(|e| e.path == "crates/digest-core/proofs/EquivCerts.lean")
            .expect("must append to existing EquivCerts.lean");
        assert_eq!(inc_cert_edit.kind, FileEditKind::CreateOrAppendFile);
        let updated_cert = apply_for_path(
            &inc_built.edits,
            "ws",
            "crates/digest-core/proofs/EquivCerts.lean",
            Some(&cert_edit.replacement),
        );
        assert_eq!(
            updated_cert.matches("import Std.Tactic.BVDecide").count(),
            1,
            "appended EquivCerts.lean must not duplicate `import` mid-file:\n{updated_cert}"
        );
        assert!(
            check_lean_proof_soundness_tokens(&updated_cert).is_ok(),
            "{updated_cert}"
        );
    }

    #[test]
    fn synthesizes_param_base_helper_for_length_and_prefix_families_with_lean_proofs() {
        let manifests = make_workspace_manifests(&["a", "b"]);
        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_sha1_hex(v: &str) -> bool {\n",
                "    v.len() == 40 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
                "\n",
                "pub fn is_blake3_hex(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
                "\n",
                "pub fn is_b3_digest(s: &str) -> bool {\n",
                "    s.strip_prefix(\"b3:\").is_some_and(|r| r.len() == 64 && r.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))\n",
                "}\n",
                "\n",
                "pub fn is_sha256_digest(s: &str) -> bool {\n",
                "    s.strip_prefix(\"sha256:\").is_some_and(|r| r.len() == 64 && r.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_sha1_hex(s: &str) -> bool {\n",
                "    s.len() == 40 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
                "\n",
                "pub fn is_blake3_hex(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
                "\n",
                "pub fn is_b3_digest(val: &str) -> bool {\n",
                "    val.strip_prefix(\"b3:\").is_some_and(|r| r.len() == 64 && r.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)))\n",
                "}\n",
                "\n",
                "pub fn is_sha256_digest(val: &str) -> bool {\n",
                "    val.strip_prefix(\"sha256:\").is_some_and(|r| r.len() == 64 && r.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)))\n",
                "}\n",
            )
            .to_owned(),
        );

        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            factor_shared_crate: true,
            synthesize_param_bases: true,
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        assert_eq!(plan.classes.len(), 4, "{plan:#?}");
        assert_eq!(
            plan.synthesized_bases.len(),
            2,
            "should synthesize one length base and one prefix base: {:#?}",
            plan.synthesized_bases
        );

        let len_base = plan
            .synthesized_bases
            .iter()
            .find(|b| b.signature_key == "(&str, Usize) -> Bool")
            .expect("must synthesize usize length base helper");
        assert!(
            len_base.name.ends_with("_with_len"),
            "expected `*_with_len`, got `{}`",
            len_base.name
        );
        assert!(
            len_base.fn_src.contains("expected_len: usize"),
            "{}",
            len_base.fn_src
        );

        let pfx_base = plan
            .synthesized_bases
            .iter()
            .find(|b| b.signature_key == "(&str, &str) -> Bool")
            .expect("must synthesize &str prefix base helper");
        assert!(
            pfx_base.name.ends_with("_with_prefix"),
            "expected `*_with_prefix`, got `{}`",
            pfx_base.name
        );
        assert!(
            pfx_base.fn_src.contains("prefix: &str"),
            "{}",
            pfx_base.fn_src
        );

        let by_name: BTreeMap<&str, &ConsolidationClass> = plan
            .classes
            .iter()
            .map(|c| (c.canonical_name.as_str(), c))
            .collect();
        assert_eq!(
            by_name["is_sha1_hex"].factored_from.as_deref(),
            Some(len_base.name.as_str())
        );
        assert_eq!(
            by_name["is_blake3_hex"].factored_from.as_deref(),
            Some(len_base.name.as_str())
        );
        assert!(
            by_name["is_sha1_hex"].canonical_fn_src.contains(", 40)"),
            "{}",
            by_name["is_sha1_hex"].canonical_fn_src
        );
        assert!(
            by_name["is_blake3_hex"].canonical_fn_src.contains(", 64)"),
            "{}",
            by_name["is_blake3_hex"].canonical_fn_src
        );
        assert_eq!(
            by_name["is_b3_digest"].factored_from.as_deref(),
            Some(pfx_base.name.as_str())
        );
        assert_eq!(
            by_name["is_sha256_digest"].factored_from.as_deref(),
            Some(pfx_base.name.as_str())
        );

        // Every member proof across all 4 classes is sound (zero sorry/axiom).
        for cls in &plan.classes {
            for m in &cls.members {
                assert!(
                    check_lean_proof_soundness_tokens(&m.lean_proof).is_ok(),
                    "unsound proof for {}:\n{}",
                    m.id,
                    m.lean_proof
                );
            }
        }

        // Full verification emits both synthesized base helpers and all 4 specializations.
        let all_verified: BTreeSet<String> = plan
            .classes
            .iter()
            .flat_map(|c| c.members.iter().map(|m| m.id.clone()))
            .collect();
        let built = build_algo_consolidation_edits(
            &plan,
            &all_verified,
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap();
        assert_eq!(built.synthesized_base_helpers, 2);
        let shared_lib = apply_for_path(&built.edits, "ws", "crates/digest-core/src/lib.rs", None);
        syn::parse_file(&shared_lib).expect("lib.rs with synthesized base helpers must parse");
        assert!(
            shared_lib.contains(&format!("pub fn {}", len_base.name)),
            "{shared_lib}"
        );
        assert!(
            shared_lib.contains(&format!("pub fn {}", pfx_base.name)),
            "{shared_lib}"
        );

        // Partial verification: verifying only `is_sha1_hex` emits ONLY the length base helper.
        let only_sha1: BTreeSet<String> = by_name["is_sha1_hex"]
            .members
            .iter()
            .map(|m| m.id.clone())
            .collect();
        let partial = build_algo_consolidation_edits(
            &plan,
            &only_sha1,
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap();
        assert_eq!(partial.synthesized_base_helpers, 1);
        let partial_lib =
            apply_for_path(&partial.edits, "ws", "crates/digest-core/src/lib.rs", None);
        syn::parse_file(&partial_lib).expect("partial lib.rs parses");
        assert!(partial_lib.contains(&format!("pub fn {}", len_base.name)));
        assert!(!partial_lib.contains(&format!("pub fn {}", pfx_base.name)));

        // Disabling `synthesize_param_bases` leaves `synthesized_bases` empty.
        let cfg_off = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            synthesize_param_bases: false,
            ..AlgoConsolidateConfig::default()
        };
        let off_plan = plan_algo_consolidation(&sources, &manifests, &cfg_off).unwrap();
        assert!(off_plan.synthesized_bases.is_empty());
        assert!(off_plan.classes.iter().all(|c| c.factored_from.is_none()));
    }

    #[test]
    fn cross_repo_fleet_leaf_consolidation_delegates_directly_without_scaffolding_duplicate_crate()
    {
        let mut manifests = make_workspace_manifests(&["a", "b"]);
        // Crate `b` already declares `onix-core-primitives` directly.
        manifests.insert(
            ("ws".to_owned(), "crates/b/Cargo.toml".to_owned()),
            "[package]\nname = \"b\"\nversion.workspace = true\nedition.workspace = true\n\n[dependencies]\nonix-core-primitives = { workspace = true }\n".to_owned(),
        );

        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn check_digest_a(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn check_digest_b(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );

        let leaf_src = concat!(
            "#![no_std]\n",
            "pub fn is_blake3_hex(v: &str) -> bool {\n",
            "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n",
        );

        // 1. With non-empty `dep_spec`, both crates delegate directly to `onix_core_primitives`
        //    and NO duplicate local `crates/vein-shared-core` crate is scaffolded!
        let fleet_leaves = vec![FleetLeafSource {
            crate_name: "onix-core-primitives".to_owned(),
            dep_spec: "{ path = \"../../onix-core/crates/onix-core-primitives\" }".to_owned(),
            rel_path: "src/lib.rs".to_owned(),
            source: leaf_src.to_owned(),
        }];
        let cfg = AlgoConsolidateConfig::default();
        let plan = plan_algo_consolidation_against_fleet(&sources, &manifests, &fleet_leaves, &cfg)
            .unwrap();
        assert_eq!(plan.classes.len(), 1, "{plan:#?}");
        let cls = &plan.classes[0];
        assert!(cls.reused_existing);
        assert_eq!(
            cls.external_crate_name.as_deref(),
            Some("onix-core-primitives")
        );
        assert_eq!(
            cls.external_dep_spec.as_deref(),
            Some("{ path = \"../../onix-core/crates/onix-core-primitives\" }")
        );
        assert_eq!(cls.canonical_name, "is_blake3_hex");
        assert_eq!(cls.members.len(), 2);
        for m in &cls.members {
            assert!(
                check_lean_proof_soundness_tokens(&m.lean_proof).is_ok(),
                "fleet proof must be sound:\n{}",
                m.lean_proof
            );
        }

        let verified: BTreeSet<String> = cls.members.iter().map(|m| m.id.clone()).collect();
        let built = build_algo_consolidation_edits_with_witnesses(
            &plan,
            &verified,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap();

        assert_eq!(built.consolidated_classes, 1);
        assert_eq!(built.rewritten_functions, 2);
        assert!(
            built.proof_cert_path.is_none(),
            "all-external consolidation must not scaffold local shared crate cert"
        );
        assert!(
            built
                .edits
                .iter()
                .all(|e| !e.path.starts_with("crates/vein-shared-core") && e.path != "Cargo.toml"),
            "must NOT scaffold duplicate local shared crate or edit root Cargo.toml: {:#?}",
            built.edits
        );

        let updated_a = apply_for_path(
            &built.edits,
            "ws",
            "crates/a/src/lib.rs",
            sources
                .get(&("ws".to_owned(), "crates/a/src/lib.rs".to_owned()))
                .map(String::as_str),
        );
        syn::parse_file(&updated_a).expect("delegated crate `a` parses");
        assert!(
            updated_a.contains("onix_core_primitives::is_blake3_hex(v)"),
            "{updated_a}"
        );

        let updated_a_manifest = apply_for_path(
            &built.edits,
            "ws",
            "crates/a/Cargo.toml",
            manifests
                .get(&("ws".to_owned(), "crates/a/Cargo.toml".to_owned()))
                .map(String::as_str),
        );
        assert!(
            updated_a_manifest.contains(
                "onix-core-primitives = { path = \"../../onix-core/crates/onix-core-primitives\" }"
            ),
            "{updated_a_manifest}"
        );
        assert!(
            built.edits.iter().all(|e| e.path != "crates/b/Cargo.toml"),
            "crate `b` already declares `onix-core-primitives` and must not be edited"
        );

        // 2. With empty `dep_spec`, ONLY crate `b` (already declaring the dep) is consolidated!
        let existing_dep_only = vec![FleetLeafSource {
            crate_name: "onix-core-primitives".to_owned(),
            dep_spec: String::new(),
            rel_path: "src/lib.rs".to_owned(),
            source: leaf_src.to_owned(),
        }];
        let plan_dep_only =
            plan_algo_consolidation_against_fleet(&sources, &manifests, &existing_dep_only, &cfg)
                .unwrap();
        assert_eq!(plan_dep_only.classes.len(), 1);
        assert_eq!(plan_dep_only.classes[0].members.len(), 1);
        assert_eq!(plan_dep_only.classes[0].members[0].crate_name, "b");
        assert_eq!(plan_dep_only.classes[0].skipped.len(), 1);
    }

    #[test]
    fn cost_guided_canonical_selector_prefers_concise_no_std_iterator_over_imperative_loop() {
        let manifests = make_workspace_manifests(&["a", "b"]);
        let mut sources = BTreeMap::new();
        // Crate `a` (lexicographically earlier) uses a verbose imperative `for` loop.
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_blake3_hex(v: &str) -> bool {\n",
                "    if v.len() != 64 {\n",
                "        return false;\n",
                "    }\n",
                "    for b in v.bytes() {\n",
                "        if !(b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) {\n",
                "            return false;\n",
                "        }\n",
                "    }\n",
                "    true\n",
                "}\n",
            )
            .to_owned(),
        );
        // Crate `b` uses a concise `#![no_std]` iterator expression.
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_blake3_hex(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
            )
            .to_owned(),
        );

        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        assert_eq!(plan.classes.len(), 1, "{plan:#?}");
        let canonical_src = &plan.classes[0].canonical_fn_src;
        assert!(
            canonical_src.contains("v.bytes().all(") && !canonical_src.contains("for b in"),
            "cost-guided selector must prefer concise iterator body over imperative for loop:\n{canonical_src}"
        );

        // Verify individual cost predicates directly.
        let std_fn: syn::ItemFn =
            syn::parse_str("pub fn f(s: &str) -> String { std::string::String::from(s) }").unwrap();
        let no_std_fn: syn::ItemFn =
            syn::parse_str("pub fn f(s: &str) -> bool { s.len() == 64 }").unwrap();
        let mut_loop_fn: syn::ItemFn = syn::parse_str(
            "pub fn f(xs: &[u8]) -> usize { let mut n = 0; for _ in xs { n += 1; } n }",
        )
        .unwrap();
        assert!(!fn_is_no_std_clean(&std_fn));
        assert!(fn_is_no_std_clean(&no_std_fn));
        assert!(!fn_no_for_loop_mutation(&mut_loop_fn));
        assert!(fn_no_for_loop_mutation(&no_std_fn));
        assert!(fn_ast_node_count(&no_std_fn) < fn_ast_node_count(&mut_loop_fn));
    }

    #[test]
    fn canonical_overrides_and_exclude_symbols_control_consolidation() {
        let manifests = make_workspace_manifests(&["a", "b", "c"]);
        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_blake3_hex(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn check_digest(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/c/src/lib.rs".to_owned()),
            concat!(
                "pub fn legacy_excluded_hex(s: &str) -> bool {\n",
                "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
                "}\n",
            )
            .to_owned(),
        );

        let mut canonical_overrides = BTreeMap::new();
        canonical_overrides.insert(
            "is_blake3_hex".to_owned(),
            "crunch-digest-core::valid_digest".to_owned(),
        );
        let mut exclude_symbols = BTreeSet::new();
        exclude_symbols.insert("legacy_excluded_hex".to_owned());

        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "crunch-digest-core".to_owned(),
            canonical_overrides,
            exclude_symbols,
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        assert_eq!(plan.classes.len(), 1, "{plan:#?}");
        let cls = &plan.classes[0];
        assert_eq!(cls.canonical_name, "valid_digest");
        assert!(
            cls.canonical_fn_src.starts_with("pub fn valid_digest("),
            "{}",
            cls.canonical_fn_src
        );
        assert_eq!(cls.members.len(), 2);
        assert!(
            cls.members
                .iter()
                .all(|m| m.symbol != "legacy_excluded_hex"),
            "excluded symbol must not be consolidated: {:#?}",
            cls.members
        );
    }

    #[test]
    fn synthesizes_two_hole_prefix_and_len_base_helper_with_lean_proofs() {
        let manifests = make_workspace_manifests(&["a", "b"]);
        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_b3_digest(s: &str) -> bool {\n",
                "    s.strip_prefix(\"b3:\").is_some_and(|r| r.len() == 64 && r.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))\n",
                "}\n",
                "\n",
                "pub fn is_sha1_digest(s: &str) -> bool {\n",
                "    s.strip_prefix(\"sha1:\").is_some_and(|r| r.len() == 40 && r.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))\n",
                "}\n",
            )
            .to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            concat!(
                "pub fn is_b3_digest(val: &str) -> bool {\n",
                "    val.strip_prefix(\"b3:\").is_some_and(|r| r.len() == 64 && r.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)))\n",
                "}\n",
                "\n",
                "pub fn is_sha1_digest(val: &str) -> bool {\n",
                "    val.strip_prefix(\"sha1:\").is_some_and(|r| r.len() == 40 && r.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)))\n",
                "}\n",
            )
            .to_owned(),
        );

        let cfg = AlgoConsolidateConfig {
            shared_crate_name: "digest-core".to_owned(),
            factor_shared_crate: true,
            synthesize_param_bases: true,
            ..AlgoConsolidateConfig::default()
        };
        let plan = plan_algo_consolidation(&sources, &manifests, &cfg).unwrap();
        assert_eq!(plan.classes.len(), 2, "{plan:#?}");
        assert_eq!(
            plan.synthesized_bases.len(),
            1,
            "expected one 2-hole `(prefix, expected_len)` synthesized base helper: {:#?}",
            plan.synthesized_bases
        );
        let base = &plan.synthesized_bases[0];
        assert!(
            base.name.ends_with("_with_prefix_and_len"),
            "expected `*_with_prefix_and_len`, got `{}`",
            base.name
        );
        assert_eq!(base.signature_key, "(&str, &str, Usize) -> Bool");
        assert!(
            base.fn_src.contains("prefix: &str") && base.fn_src.contains("expected_len: usize"),
            "{}",
            base.fn_src
        );

        let by_name: BTreeMap<&str, &ConsolidationClass> = plan
            .classes
            .iter()
            .map(|c| (c.canonical_name.as_str(), c))
            .collect();
        assert_eq!(
            by_name["is_b3_digest"].factored_from.as_deref(),
            Some(base.name.as_str())
        );
        assert_eq!(
            by_name["is_sha1_digest"].factored_from.as_deref(),
            Some(base.name.as_str())
        );
        assert!(
            by_name["is_b3_digest"]
                .canonical_fn_src
                .contains("\"b3:\", 64)"),
            "{}",
            by_name["is_b3_digest"].canonical_fn_src
        );
        assert!(
            by_name["is_sha1_digest"]
                .canonical_fn_src
                .contains("\"sha1:\", 40)"),
            "{}",
            by_name["is_sha1_digest"].canonical_fn_src
        );

        for cls in &plan.classes {
            for m in &cls.members {
                assert!(
                    check_lean_proof_soundness_tokens(&m.lean_proof).is_ok(),
                    "unsound 2-hole proof for {}:\n{}",
                    m.id,
                    m.lean_proof
                );
            }
        }

        let all_verified: BTreeSet<String> = plan
            .classes
            .iter()
            .flat_map(|c| c.members.iter().map(|m| m.id.clone()))
            .collect();
        let built = build_algo_consolidation_edits(
            &plan,
            &all_verified,
            &BTreeMap::new(),
            &sources,
            &manifests,
        )
        .unwrap();
        assert_eq!(built.synthesized_base_helpers, 1);
        let shared_lib = apply_for_path(&built.edits, "ws", "crates/digest-core/src/lib.rs", None);
        syn::parse_file(&shared_lib).expect("shared lib.rs with 2-hole base helper must parse");
        assert!(
            shared_lib.contains(&format!("pub fn {}", base.name)),
            "{shared_lib}"
        );
    }

    #[test]
    fn wave35_const_fn_consolidation_preserves_const_and_blocks_e0015() {
        let mut manifests = BTreeMap::new();
        manifests.insert(
            ("ws".to_owned(), "Cargo.toml".to_owned()),
            "[workspace]\nmembers = [\"crates/a\", \"crates/b\", \"crates/shared\"]\n".to_owned(),
        );
        manifests.insert(
            ("ws".to_owned(), "crates/a/Cargo.toml".to_owned()),
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n".to_owned(),
        );
        manifests.insert(
            ("ws".to_owned(), "crates/b/Cargo.toml".to_owned()),
            "[package]\nname = \"b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n".to_owned(),
        );
        manifests.insert(
            ("ws".to_owned(), "crates/shared/Cargo.toml".to_owned()),
            "[package]\nname = \"shared\"\nversion = \"0.1.0\"\nedition = \"2024\"\n".to_owned(),
        );

        let const_hex = concat!(
            "pub const fn hex_nibble(byte: u8) -> Option<u8> {\n",
            "    match byte {\n",
            "        b'0'..=b'9' => Some(byte - b'0'),\n",
            "        b'a'..=b'f' => Some(byte - b'a' + 10),\n",
            "        b'A'..=b'F' => Some(byte - b'A' + 10),\n",
            "        _ => None,\n",
            "    }\n",
            "}\n",
        );
        let non_const_hex = const_hex.replace("pub const fn", "pub fn");

        // Case 1: New shared crate with 1 `const fn` + 1 non-`const` `fn` -> canonical MUST be
        // `pub const fn` so BOTH members can delegate legally without Rust E0015.
        let mut sources = BTreeMap::new();
        sources.insert(
            ("ws".to_owned(), "crates/a/src/lib.rs".to_owned()),
            const_hex.to_owned(),
        );
        sources.insert(
            ("ws".to_owned(), "crates/b/src/lib.rs".to_owned()),
            non_const_hex.clone(),
        );
        let plan = plan_algo_consolidation(
            &sources,
            &manifests,
            &AlgoConsolidateConfig {
                shared_crate_name: "vein-shared-core".to_owned(),
                min_nodes: 3,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(plan.classes.len(), 1, "{plan:#?}");
        assert!(
            plan.classes[0]
                .canonical_fn_src
                .starts_with("pub const fn "),
            "canonical helper must preserve `const fn`: {}",
            plan.classes[0].canonical_fn_src
        );
        assert_eq!(plan.classes[0].members.len(), 2);

        // Case 2: Existing non-`const` shared helper in `crates/shared/src/lib.rs` -> `const fn`
        // member in `crates/a` MUST be skipped (never emit E0015), while non-`const` `crates/b`
        // still delegates safely.
        sources.insert(
            ("ws".to_owned(), "crates/shared/src/lib.rs".to_owned()),
            format!("#![no_std]\n\n{non_const_hex}"),
        );
        let plan_existing = plan_algo_consolidation(
            &sources,
            &manifests,
            &AlgoConsolidateConfig {
                shared_crate_name: "shared".to_owned(),
                into_existing_crate: true,
                min_nodes: 3,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(plan_existing.classes.len(), 1, "{plan_existing:#?}");
        assert_eq!(plan_existing.classes[0].members.len(), 1);
        assert_eq!(plan_existing.classes[0].members[0].crate_name, "b");
        assert!(
            plan_existing.classes[0]
                .skipped
                .iter()
                .any(|s| s.path == "crates/a/src/lib.rs" && s.reason.contains("const fn")),
            "expected const fn member to be skipped cleanly: {:?}",
            plan_existing.classes[0].skipped
        );
    }
}
