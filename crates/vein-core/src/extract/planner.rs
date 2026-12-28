//! Match triage, canonical root selection, and Tier 1 action construction.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;
use syn::visit::Visit;

use super::acyclicity::{adj_can_reach, adj_delegation_is_acyclic};
use super::anti_unify::{
    AntiUnification, anti_unify, anti_unify_with_closures, anti_unify_with_inferred, helper_name,
    idents_in, node_byte_span, node_pos_span, render_helper,
};
use super::block_extract::{BlockLiteralParams, plan_same_file_block_extraction_with_params};
use super::cluster_plan::{GroupMode, GroupTarget, PlannedHelper};
use super::cross_crate::{CrossCrateOutcome, PlannedSharedCrate};
use super::cross_struct::{
    CrossStructPlan, CrossStructTarget, plan_cross_struct_field_helper,
    plan_cross_struct_trait_extract,
};
use super::diff::render_unified_diff;
use super::edits::{
    action_non_ws_byte_delta, apply_file_edits, block_byte_span, fn_item_start_byte,
    line_indent_at_offset, prune_unused_after_delegation,
};
use super::equivalence::{
    EquivalenceCheck, check_semantic_equivalence, check_strict_alpha_equivalence,
    extract_simple_params, has_impl_trait_in_inputs, is_thin_delegation_block,
    is_thin_delegation_wrapper, thin_delegation_callee,
};
use super::methods::{
    ImplMethod, MethodRejection, check_same_impl_pair, find_impl_method, find_module_fn,
    is_trivial_field_getter_block, method_call_target, method_view, module_items,
    plan_private_inline, qualify, unit_visibility, walk_modules,
};
use super::resolve::{FileImportEnv, TargetModuleState};
use super::{
    BlockExtractionPolicy, ByteSavingsPolicy, CreateSharedCratePolicy, CrossCrateExtraction,
    DepDelegationPolicy, ExtractConfig, ExtractionAction, ExtractionActionKind, ExtractionPlan,
    FileEdit, FileEditKind, ManualExtractionPlan, ManualPlanReason, MethodExtraction,
    SemanticInferencePolicy, SourceKey,
};
use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef, ExactMatchKind, SourceRole};
use crate::macro_ast::{FormatMacroArg, ParsedMacroBody, parse_known_macro};
use crate::normalize::{PrimitiveConstMap, UnitKind, collect_primitive_consts, strip_parens_expr};
use crate::semantic::{self, pat_idents};
use crate::unit_graph::UnitGraph;
use crate::workspace::WorkspaceGraph;

/// Plan safe Tier 1 mechanical extractions and Tier 2 manual refactoring plans.
///
/// `sources` maps `(repo, relative_path)` to UTF-8 file contents. Equivalent to
/// [`plan_extractions_with_workspace`] without any `Cargo.toml` manifests, so cross-crate
/// clones always yield Tier 2 plans.
pub fn plan_extractions(
    report: &AnalysisReport,
    sources: &BTreeMap<SourceKey, String>,
    config: &ExtractConfig,
) -> ExtractionPlan {
    plan_extractions_with_workspace(report, sources, &BTreeMap::new(), config)
}

/// [`plan_extractions`] with the repositories' `Cargo.toml` contents, keyed by
/// `(repo, relative_manifest_path)`.
///
/// With [`CrossCrateExtraction::Enabled`] and non-empty `manifests`, exact clones spanning
/// two crates of one workspace are extracted into the crate recommended by
/// [`WorkspaceGraph::recommend_shared_crate`], wiring `pub mod` and path dependencies.
pub fn plan_extractions_with_workspace(
    report: &AnalysisReport,
    sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
    config: &ExtractConfig,
) -> ExtractionPlan {
    plan_extractions_with_unit_graph(report, sources, manifests, None, config)
}

/// [`plan_extractions_with_workspace`] enriched with an optional [`UnitGraph`] for
/// dependency-reuse version/directness checks, feature-aware external dependency
/// validation, and workspace shared-crate synthesis.
pub fn plan_extractions_with_unit_graph(
    report: &AnalysisReport,
    sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
    unit_graph: Option<&UnitGraph>,
    config: &ExtractConfig,
) -> ExtractionPlan {
    let parsed_files: BTreeMap<SourceKey, syn::File> = sources
        .iter()
        .filter_map(|(key, src)| syn::parse_file(src).ok().map(|file| (key.clone(), file)))
        .collect();
    let file_envs: BTreeMap<SourceKey, FileImportEnv> = parsed_files
        .iter()
        .map(|(key, file)| (key.clone(), FileImportEnv::from_file(file)))
        .collect();
    let file_call_graphs: BTreeMap<SourceKey, CallGraph> = parsed_files
        .iter()
        .map(|(key, file)| (key.clone(), build_file_call_graph(&key.1, file)))
        .collect();
    let file_indirect_calls: BTreeMap<SourceKey, BTreeSet<String>> = parsed_files
        .iter()
        .map(|(key, file)| (key.clone(), build_file_indirect_calls(file)))
        .collect();
    let cross_crate_active = config.cross_crate == CrossCrateExtraction::Enabled
        || config.create_shared_crate == CreateSharedCratePolicy::Enabled;
    let workspace = (cross_crate_active && !manifests.is_empty())
        .then(|| WorkspaceGraph::from_manifests(manifests));

    let mut planner = Planner {
        sources,
        manifests,
        parsed_files: &parsed_files,
        file_envs: &file_envs,
        config,
        workspace: workspace.as_ref(),
        unit_graph,
        actions: Vec::new(),
        manual_plans: Vec::new(),
        delegated_to: BTreeMap::new(),
        target_modules: BTreeMap::new(),
        planned_helpers: BTreeMap::new(),
        planned_mod_decls: BTreeMap::new(),
        created_crates: BTreeMap::new(),
        reused_helpers: BTreeSet::new(),
        rewritten: BTreeSet::new(),
        removed: BTreeSet::new(),
        claimed: BTreeMap::new(),
        helper_names: BTreeMap::new(),
        file_call_graphs,
        file_indirect_calls,
        impl_call_graphs: BTreeMap::new(),
    };
    planner.plan_clusters(report);
    let handled = planner.plan_cross_struct_traits(report);
    for idx in earliest_site_order(report) {
        if !handled.contains(&idx) {
            planner.plan_match(&report.matches[idx]);
        }
    }

    ExtractionPlan {
        actions: planner.actions,
        manual_plans: planner.manual_plans,
    }
}

/// Exact matches in deterministic earliest-site order so clusters naturally form a flat
/// star topology pointing to the earliest/most-visible canonical function.
fn earliest_site_order(report: &AnalysisReport) -> Vec<usize> {
    let sort_key = |m: &CloneMatch| {
        (
            m.exact_ast_match != ExactMatchKind::ExactNormalizedAst,
            m.left.repo.as_str().min(m.right.repo.as_str()).to_owned(),
            m.left.path.as_str().min(m.right.path.as_str()).to_owned(),
            m.left.start_line.min(m.right.start_line),
            m.left.start_line.max(m.right.start_line),
        )
    };
    let mut indices: Vec<usize> = (0..report.matches.len()).collect();
    indices.sort_by_cached_key(|&i| (sort_key(&report.matches[i]), i));
    indices
}

/// Mutable planning state threaded across all matches.
pub(super) struct Planner<'a> {
    pub(super) sources: &'a BTreeMap<SourceKey, String>,
    /// `Cargo.toml` contents keyed like `sources` (empty unless cross-crate planning).
    pub(super) manifests: &'a BTreeMap<SourceKey, String>,
    pub(super) parsed_files: &'a BTreeMap<SourceKey, syn::File>,
    pub(super) file_envs: &'a BTreeMap<SourceKey, FileImportEnv>,
    pub(super) config: &'a ExtractConfig,
    /// Crate graph, present only when cross-crate extraction is enabled.
    pub(super) workspace: Option<&'a WorkspaceGraph>,
    /// Optional unified dependency/unit graph for dep metadata and feature checks.
    pub(super) unit_graph: Option<&'a UnitGraph>,
    actions: Vec<ExtractionAction>,
    manual_plans: Vec<ManualExtractionPlan>,
    /// Units already rewritten to delegate to a canonical root, so clusters produce a
    /// clean star topology without overlapping byte spans.
    pub(super) delegated_to: BTreeMap<UnitIdentity, CodeUnitRef>,
    /// Names, imports, and globs already planned into each extraction target module, to
    /// avoid duplicate definitions and conflicting or shadowing imports.
    pub(super) target_modules: BTreeMap<SourceKey, TargetModuleState>,
    /// Shared helpers planned into each target module, reusable by later groups.
    pub(super) planned_helpers: BTreeMap<SourceKey, Vec<PlannedHelper>>,
    /// `mod` declaration lines planned per crate root file, keyed by module name.
    pub(super) planned_mod_decls: BTreeMap<SourceKey, BTreeMap<String, String>>,
    /// Newly synthesized shared crates planned in this run, keyed by `(repo, crate_name)`.
    pub(super) created_crates: BTreeMap<(String, String), PlannedSharedCrate>,
    /// `(repo, target path, name)` of existing target-module helpers an action reuses.
    pub(super) reused_helpers: BTreeSet<(String, String, String)>,
    /// Units whose body (or whole definition) an earlier action already rewrites.
    pub(super) rewritten: BTreeSet<UnitIdentity>,
    /// Units an earlier action deletes; nothing may delegate to them afterwards.
    pub(super) removed: BTreeSet<UnitIdentity>,
    /// Byte spans (with replacement text) of every planned `ReplaceSpan` edit per file;
    /// later actions must not overlap them, except with a byte-identical edit, so any
    /// subset of actions composes.
    pub(super) claimed: BTreeMap<SourceKey, Vec<ClaimedSpan>>,
    /// Parameterized helper names already planned per file.
    pub(super) helper_names: BTreeMap<SourceKey, BTreeSet<String>>,
    /// Intra-file call graph (existing direct calls ∪ planned same-file delegations)
    /// over module-level functions, keyed by `(repo, path)`.
    file_call_graphs: BTreeMap<SourceKey, CallGraph>,
    /// Module-level functions in each file whose body contains an indirect call
    /// (fn-pointer/closure/local-variable/field callee, const/static callee, or
    /// non-allowlisted macro), keyed by `(repo, path)`.
    file_indirect_calls: BTreeMap<SourceKey, BTreeSet<String>>,
    /// Intra-`impl` method call graph (existing calls ∪ planned method delegations),
    /// keyed by `((repo, path), (impl_start_line, impl_start_col))`.
    impl_call_graphs: BTreeMap<(SourceKey, (usize, usize)), CallGraph>,
}

/// Directed call graph mapping caller symbol -> set of callee symbols.
type CallGraph = BTreeMap<String, BTreeSet<String>>;

/// A planned `ReplaceSpan` edit: its byte span and replacement text.
pub(super) type ClaimedSpan = ((usize, usize), String);

/// One side of a candidate extraction: the parsed function, its module, and its file.
pub(super) struct FnSite<'a> {
    pub(super) unit: &'a CodeUnitRef,
    pub(super) func: &'a syn::ItemFn,
    /// Inline module path of the function within its file (empty at the file root).
    pub(super) module: Vec<String>,
    pub(super) file: &'a syn::File,
    /// Import environment of the function's module.
    pub(super) env: Cow<'a, FileImportEnv>,
    pub(super) src: &'a str,
}

fn identity_pair(a: &CodeUnitRef, b: &CodeUnitRef) -> [UnitIdentity; 2] {
    [UnitIdentity::from_ref(a), UnitIdentity::from_ref(b)]
}

pub(super) fn spans_overlap(a: (usize, usize), b: (usize, usize)) -> bool {
    (a.0 < b.1 && b.0 < a.1) || a.0 == b.0
}

/// Import environment of inline module `module` of `file` (the file's own for `[]`).
fn module_env<'e>(
    file: &syn::File,
    file_env: &'e FileImportEnv,
    module: &[String],
) -> Option<Cow<'e, FileImportEnv>> {
    if module.is_empty() {
        return Some(Cow::Borrowed(file_env));
    }
    let items = module_items(file, module)?;
    Some(Cow::Owned(FileImportEnv::from_file(&syn::File {
        shebang: None,
        attrs: Vec::new(),
        items: items.to_vec(),
    })))
}

impl<'a> Planner<'a> {
    /// Whether `unit` belongs to a read-only dependency or explicitly read-only repository
    /// and must never be modified by any Tier 1 auto-extraction.
    pub(super) fn is_read_only(&self, unit: &CodeUnitRef) -> bool {
        unit.role.is_dependency() || self.config.read_only_repos.contains(&unit.repo)
    }

    fn manual(
        &mut self,
        m: &CloneMatch,
        reason: ManualPlanReason,
        suggested_signature: Option<String>,
        guidance: String,
    ) {
        self.manual_plans.push(ManualExtractionPlan {
            left: m.left.clone(),
            right: m.right.clone(),
            jaccard: m.jaccard,
            containment: m.containment,
            exact_ast_match: m.exact_ast_match,
            reason,
            suggested_signature,
            guidance,
        });
    }

    fn lookup_fn(&self, u: &CodeUnitRef) -> Option<&'a syn::ItemFn> {
        let parsed: &'a BTreeMap<SourceKey, syn::File> = self.parsed_files;
        let file = parsed.get(&(u.repo.clone(), u.path.clone()))?;
        find_module_fn(file, u).map(|f| f.func)
    }

    pub(super) fn site<'u>(&self, unit: &'u CodeUnitRef) -> Option<FnSite<'u>>
    where
        'a: 'u,
    {
        let key = (unit.repo.clone(), unit.path.clone());
        let parsed: &'a BTreeMap<SourceKey, syn::File> = self.parsed_files;
        let envs: &'a BTreeMap<SourceKey, FileImportEnv> = self.file_envs;
        let sources: &'a BTreeMap<SourceKey, String> = self.sources;
        let file = parsed.get(&key)?;
        let src = sources.get(&key)?;
        let found = find_module_fn(file, unit)?;
        let env = module_env(file, envs.get(&key)?, &found.module)?;
        Some(FnSite {
            unit,
            func: found.func,
            module: found.module,
            file,
            env,
            src,
        })
    }

    /// Whether an earlier action delegates some unit to `unit` (so `unit` must survive).
    pub(super) fn is_delegation_target(&self, unit: &CodeUnitRef) -> bool {
        let id = UnitIdentity::from_ref(unit);
        self.delegated_to
            .values()
            .any(|v| UnitIdentity::from_ref(v) == id)
    }

    /// Sequence number of the next action.
    pub(super) fn next_seq(&self) -> usize {
        self.actions.len() + 1
    }

    /// Whether `span` in `key` overlaps an earlier action's span edit (byte-identical
    /// edits shared by several actions do not count as overlapping).
    pub(super) fn span_claimed(
        &self,
        key: &SourceKey,
        span: (usize, usize),
        replacement: &str,
    ) -> bool {
        self.claimed.get(key).is_some_and(|taken| {
            taken
                .iter()
                .any(|(t, r)| spans_overlap(*t, span) && !(*t == span && r == replacement))
        })
    }

    /// Record `action` unless it targets a read-only repo/unit or one of its span edits
    /// overlaps an earlier action's.
    pub(super) fn commit(&mut self, action: ExtractionAction) -> Result<(), String> {
        let dep_delegate_safe = action.kind == ExtractionActionKind::DelegateToDependency
            && action.canonical.role.is_dependency()
            && !self.is_read_only(&action.duplicate)
            && !action.edits.is_empty()
            && action.edits.iter().all(|e| {
                e.repo == action.duplicate.repo
                    && e.repo != action.canonical.repo
                    && !self.config.read_only_repos.contains(&e.repo)
            });
        let standard_safe = !self.is_read_only(&action.canonical)
            && !self.is_read_only(&action.duplicate)
            && !action
                .edits
                .iter()
                .any(|e| self.config.read_only_repos.contains(&e.repo));
        if !(dep_delegate_safe || standard_safe) {
            return Err(
                "refusing to emit auto-extraction touching a read-only dependency or repository"
                    .to_owned(),
            );
        }
        if self.config.byte_savings == ByteSavingsPolicy::RequireShrinkage {
            let (pre_bytes, post_bytes) =
                action_non_ws_byte_delta(&action, self.sources, self.manifests)?;
            if post_bytes >= pre_bytes {
                let delta = post_bytes as isize - pre_bytes as isize;
                return Err(format!(
                    "extraction is not net-subtractive ({pre_bytes} -> {post_bytes} non-whitespace bytes, delta {delta:+}); skipping additive plan"
                ));
            }
        }
        let spans: Vec<(SourceKey, (usize, usize), &str)> = action
            .edits
            .iter()
            .filter(|e| e.kind == FileEditKind::ReplaceSpan)
            .map(|e| {
                (
                    (e.repo.clone(), e.path.clone()),
                    (e.start_byte, e.end_byte),
                    e.replacement.as_str(),
                )
            })
            .collect();
        for (key, span, replacement) in &spans {
            if self.span_claimed(key, *span, replacement) {
                return Err(format!(
                    "edit {}..{} in `{}` overlaps an earlier planned extraction",
                    span.0, span.1, key.1
                ));
            }
        }
        for (key, span, replacement) in spans {
            let taken = self.claimed.entry(key).or_default();
            if !taken.iter().any(|(t, r)| *t == span && r == replacement) {
                taken.push((span, replacement.to_owned()));
            }
        }
        self.actions.push(action);
        Ok(())
    }

    /// Resolve transitive canonical roots and pick the canonical/duplicate pair, or `None`
    /// when both sides already share a root or the chosen duplicate was already delegated.
    fn roots(&self, m: &CloneMatch) -> Option<(CodeUnitRef, CodeUnitRef)> {
        let left_root = resolve_root(&m.left, &self.delegated_to);
        let right_root = resolve_root(&m.right, &self.delegated_to);
        let (left_id, right_id) = (
            UnitIdentity::from_ref(&left_root),
            UnitIdentity::from_ref(&right_root),
        );
        if left_id == right_id {
            return None;
        }
        // When one root was already extracted (and possibly removed via `--inline-cross-file`),
        // keep it as the canonical anchor so the remaining un-extracted member can reuse its
        // planned helper (or receive a manual plan) rather than being silently dropped.
        let left_rewritten = self.rewritten.contains(&left_id);
        let right_rewritten = self.rewritten.contains(&right_id);
        let (canonical_ref, duplicate_ref) = match (left_rewritten, right_rewritten) {
            (true, false) => (left_root, right_root),
            (false, true) => (right_root, left_root),
            _ => choose_canonical_and_duplicate(&left_root, &right_root, self.parsed_files),
        };
        if self
            .delegated_to
            .contains_key(&UnitIdentity::from_ref(&duplicate_ref))
        {
            return None;
        }
        Some((canonical_ref, duplicate_ref))
    }

    /// Whether `helper` is an existing shared helper an action already delegates the
    /// (rewritten) `other` to.
    fn already_served(&self, helper: &CodeUnitRef, other: &CodeUnitRef) -> bool {
        self.reused_helpers.contains(&(
            helper.repo.clone(),
            helper.path.clone(),
            helper.symbol.clone(),
        )) && self.rewritten.contains(&UnitIdentity::from_ref(other))
    }

    fn plan_match(&mut self, m: &CloneMatch) {
        if self.already_served(&m.left, &m.right) || self.already_served(&m.right, &m.left) {
            return;
        }
        let left_ro = self.is_read_only(&m.left);
        let right_ro = self.is_read_only(&m.right);
        if left_ro || right_ro {
            if left_ro && right_ro {
                return self.not_auto(
                    m,
                    format!(
                        "both `{}` and `{}` are read-only dependencies/repositories and will not be modified",
                        m.left.repo, m.right.repo
                    ),
                    None,
                );
            }
            let (fp, ro) = if left_ro {
                (&m.right, &m.left)
            } else {
                (&m.left, &m.right)
            };
            let sig = self
                .lookup_fn(fp)
                .or_else(|| self.lookup_fn(ro))
                .map(format_signature_scaffold);
            if ro.role.is_dependency() {
                let mut skip_note: Option<String> = None;
                if self.config.delegate_to_deps == DepDelegationPolicy::Enabled
                    && m.kind == UnitKind::Function
                {
                    match self.try_delegate_to_dependency(fp, ro) {
                        Ok(()) => return,
                        Err(why) => skip_note = Some(why),
                    }
                }
                let reason = self.replace_with_dependency_reason(fp, ro, skip_note.as_deref());
                let guidance = match &reason {
                    ManualPlanReason::ReplaceWithDependency { detail, .. } => detail.clone(),
                    _ => String::new(),
                };
                return self.manual(m, reason, sig, guidance);
            }
            return self.not_auto(
                m,
                format!(
                    "repository `{}` is marked read-only and will not be modified",
                    ro.repo
                ),
                sig,
            );
        }
        match m.kind {
            UnitKind::File => {
                return self.manual(
                    m,
                    ManualPlanReason::WholeFileMatch,
                    None,
                    "Consolidate duplicated module logic into a shared module or crate.".to_owned(),
                );
            }
            UnitKind::Method => {
                if self.config.method_extraction == MethodExtraction::CrossStructAndTrait
                    && let Some(pair) = self.cross_struct_pair(m)
                {
                    return self.plan_field_helper_match(m, &pair);
                }
                if self.config.method_extraction.delegates_same_impl() {
                    return self.plan_method_match(m);
                }
                return self.manual_method(m, None);
            }
            UnitKind::Block => {
                if self.config.block_extraction == BlockExtractionPolicy::Enabled
                    && same_file(&m.left, &m.right)
                    && (m.exact_ast_match == ExactMatchKind::ExactNormalizedAst
                        || (m.exact_ast_match == ExactMatchKind::LiteralParameterized
                            && self.config.auto_parameterize.literal_max_params().is_some()))
                {
                    if let Err(detail) = self.plan_block_match(m) {
                        self.not_auto(m, detail, None);
                    }
                    return;
                }
                return self.manual(
                    m,
                    ManualPlanReason::NotAutoExtractable {
                        detail: "sub-function block clone requires extracting a shared helper block"
                            .to_owned(),
                    },
                    None,
                    "Extract the shared inner block into a private helper function taking the captured locals.".to_owned(),
                );
            }
            UnitKind::Function => {}
        }

        if !matches!(
            m.exact_ast_match,
            ExactMatchKind::ExactNormalizedAst | ExactMatchKind::LiteralParameterized
        ) {
            let sig = self.lookup_fn(&m.left).map(format_signature_scaffold);
            let mut guidance = format!(
                "Near-clone (Jaccard={:.2}, Containment={:.2}): inspect diverging branches and parameterize differences before extracting a shared helper.",
                m.jaccard, m.containment
            );
            if let Some(max_params) = self.config.auto_parameterize.closure_max_params()
                && same_file(&m.left, &m.right)
            {
                match self.plan_closure_match(m, max_params) {
                    Ok(()) => return,
                    Err(why) => {
                        guidance.push_str(&format!(" Closure anti-unification skipped: {why}."));
                    }
                }
            }
            return self.manual(m, ManualPlanReason::NearCloneDivergence, sig, guidance);
        }

        // Cross-repo seams are always Tier 2 plans (require shared crate / Cargo.toml wiring).
        if m.left.repo != m.right.repo {
            let sig = self.lookup_fn(&m.left).map(format_signature_scaffold);
            return self.manual(
                m,
                ManualPlanReason::CrossCrateOrCrossRepo,
                sig,
                format!(
                    "Cross-repo seam between `{}` and `{}`: extract into a shared crate (e.g. a common workspace/dependency crate) and replace both implementations with calls.",
                    m.left.repo, m.right.repo
                ),
            );
        }

        // Resolve transitive canonical roots; if both sides already belong to the
        // same equivalence component, skip to prevent cycles or overlapping edits.
        let Some((canonical_ref, duplicate_ref)) = self.roots(m) else {
            return;
        };
        self.plan_exact_pair(m, &canonical_ref, &duplicate_ref);
    }

    /// Build a [`ManualPlanReason::ReplaceWithDependency`] describing how first-party unit
    /// `fp` can reuse read-only dependency unit `dep`.
    fn replace_with_dependency_reason(
        &self,
        fp: &CodeUnitRef,
        dep: &CodeUnitRef,
        skip_note: Option<&str>,
    ) -> ManualPlanReason {
        let (parsed_pkg, parsed_ver) = parse_dep_repo_id(&dep.repo);
        let package = dep
            .package_name
            .clone()
            .unwrap_or_else(|| parsed_pkg.unwrap_or_else(|| dep.repo.clone()));
        let version = self
            .unit_graph
            .and_then(|ug| {
                ug.unit_for_file(&dep.repo, &dep.path)
                    .or_else(|| {
                        ug.nodes().find(|n| {
                            n.id.repo == dep.repo
                                || (n.role.is_dependency() && n.id.unit == package)
                        })
                    })
                    .and_then(|n| n.version.clone())
            })
            .or(parsed_ver);
        let already_direct_dep = match self.unit_graph {
            Some(ug) => match ug.unit_for_file(&fp.repo, &fp.path) {
                Some(fp_node) => fp_node.direct_deps.iter().any(|edge| {
                    edge.target.repo == dep.repo
                        || edge.target.unit == package
                        || edge.dep_key == package
                }),
                None => dep.role == SourceRole::DirectDependency,
            },
            None => dep.role == SourceRole::DirectDependency,
        };
        let ver_suffix = version
            .as_deref()
            .map(|v| format!(" (v{v})"))
            .unwrap_or_default();
        let symbol = dep.symbol.clone();
        let mut detail = if already_direct_dep {
            format!(
                "replace `{}/{}`::`{}` with existing direct dependency `{package}`{ver_suffix} symbol `{symbol}`",
                fp.repo, fp.path, fp.symbol
            )
        } else {
            format!(
                "add `{package}`{ver_suffix} to `[dependencies]` and replace `{}/{}`::`{}` with `{package}` symbol `{symbol}`",
                fp.repo, fp.path, fp.symbol
            )
        };
        if let Some(note) = skip_note {
            detail.push_str(&format!(" (auto-delegation skipped: {note})"));
        }
        ManualPlanReason::ReplaceWithDependency {
            package,
            version,
            symbol,
            already_direct_dep,
            detail,
        }
    }

    fn manual_method(&mut self, m: &CloneMatch, why: Option<&str>) {
        let base = "Extract shared method logic into a trait default method or free helper function taking shared fields.";
        let guidance = match why {
            Some(why) => format!("{why}: {base}"),
            None => base.to_owned(),
        };
        self.manual(m, ManualPlanReason::MethodWithReceiver, None, guidance);
    }

    fn not_auto(&mut self, m: &CloneMatch, detail: String, scaffold: Option<String>) {
        let guidance = format!("Skipped auto-rewrite ({detail}).");
        self.manual(
            m,
            ManualPlanReason::NotAutoExtractable { detail },
            scaffold,
            guidance,
        );
    }

    /// Same-file, same inherent-`impl` method clones: delegate the duplicate method.
    fn plan_method_match(&mut self, m: &CloneMatch) {
        if !matches!(
            m.exact_ast_match,
            ExactMatchKind::ExactNormalizedAst | ExactMatchKind::LiteralParameterized
        ) || m.left.repo != m.right.repo
            || m.left.path != m.right.path
        {
            return self.manual_method(m, None);
        }
        let Some((canonical_ref, duplicate_ref)) = self.roots(m) else {
            return;
        };
        if self
            .removed
            .contains(&UnitIdentity::from_ref(&canonical_ref))
        {
            return self.not_auto(
                m,
                format!(
                    "canonical method `{}` was removed by an earlier inlining action",
                    canonical_ref.symbol
                ),
                None,
            );
        }
        let key = (canonical_ref.repo.clone(), canonical_ref.path.clone());
        let parsed: &'a BTreeMap<SourceKey, syn::File> = self.parsed_files;
        let sources: &'a BTreeMap<SourceKey, String> = self.sources;
        let envs: &'a BTreeMap<SourceKey, FileImportEnv> = self.file_envs;
        let (Some(file), Some(src), Some(file_env)) =
            (parsed.get(&key), sources.get(&key), envs.get(&key))
        else {
            return self.not_auto(
                m,
                "source file unavailable or failed to parse".to_owned(),
                None,
            );
        };
        let (Some(canon), Some(dup)) = (
            find_impl_method(file, &canonical_ref),
            find_impl_method(file, &duplicate_ref),
        ) else {
            return self.manual_method(m, Some("Methods are not both located in `impl` blocks"));
        };
        let scaffold = Some(canon.method.sig.to_token_stream().to_string());
        match check_same_impl_pair(&canon, &dup) {
            Ok(()) => {}
            Err(MethodRejection::NotSameInherentImpl(why)) => {
                return self.manual_method(m, Some(&why));
            }
            Err(MethodRejection::Unsupported(why)) => return self.not_auto(m, why, scaffold),
        }
        let Some(env) = module_env(file, file_env, &canon.module) else {
            return self.not_auto(
                m,
                "enclosing module cannot be located uniquely".to_owned(),
                scaffold,
            );
        };
        let pattern_env = env.pattern_env();
        let (canon_view, dup_view) = (method_view(canon.method), method_view(dup.method));
        match check_strict_alpha_equivalence(
            &canon_view.func,
            &pattern_env,
            &dup_view.func,
            &pattern_env,
        ) {
            EquivalenceCheck::StrictMatch => {}
            EquivalenceCheck::LiteralOnlyDivergence(diffs) => {
                return self.manual(
                    m,
                    ManualPlanReason::LiteralDivergence {
                        differing_literals: diffs,
                    },
                    scaffold,
                    "Identical methods except literals: extract a shared method parameterized over the differing literal values.".to_owned(),
                );
            }
            EquivalenceCheck::NotEquivalent(reason) => return self.not_auto(m, reason, scaffold),
        }
        debug_assert_eq!(canon_view.has_receiver, dup_view.has_receiver);

        // Terminal-delegation / Lyapunov guard: skip re-delegating thin forwarding wrappers.
        if (is_thin_delegation_wrapper(&canon_view.func)
            && is_thin_delegation_wrapper(&dup_view.func))
            || (is_thin_delegation_block(&canon.method.block)
                && is_thin_delegation_block(&dup.method.block))
        {
            return;
        }

        // Intra-impl call-graph cycle guard (Theorem 2 of VeinAcyclicity.lean):
        // never emit `dup -> canon` when `canon` transitively reaches `dup`.
        let impl_key = (key.clone(), impl_span_key(canon.imp));
        self.impl_call_graphs
            .entry(impl_key.clone())
            .or_insert_with(|| build_impl_call_graph(canon.imp));
        let canon_name = canon.method.sig.ident.to_string();
        let dup_name = dup.method.sig.ident.to_string();
        let canon_reaches_dup = !self.impl_delegation_is_acyclic(&impl_key, &dup_name, &canon_name);
        let (
            eff_canon_ref,
            eff_canon,
            eff_dup_ref,
            eff_dup,
            eff_dup_sig,
            eff_canon_name,
            eff_dup_name,
        ) = if canon_reaches_dup {
            let dup_reaches_canon = self.impl_call_reaches(&impl_key, &dup_name, &canon_name);
            if !dup_reaches_canon
                && self.impl_delegation_is_acyclic(&impl_key, &canon_name, &dup_name)
                && self.can_flip_same_file(&canonical_ref, &duplicate_ref)
            {
                (
                    &duplicate_ref,
                    &dup,
                    &canonical_ref,
                    &canon,
                    &canon_view.func.sig,
                    dup_name,
                    canon_name,
                )
            } else {
                let extra = if dup_reaches_canon {
                    format!(
                        " and `{}` already reaches `{}`",
                        duplicate_ref.symbol, canonical_ref.symbol
                    )
                } else {
                    " and delegation direction cannot be flipped safely".to_owned()
                };
                return self.not_auto(
                        m,
                        format!(
                            "delegating method `{}` to `{}` would introduce a mutual-recursion / delegation cycle (`{}` already reaches `{}`{extra})",
                            duplicate_ref.symbol,
                            canonical_ref.symbol,
                            canonical_ref.symbol,
                            duplicate_ref.symbol
                        ),
                        scaffold,
                    );
            }
        } else {
            (
                &canonical_ref,
                &canon,
                &duplicate_ref,
                &dup,
                &dup_view.func.sig,
                canon_name,
                dup_name,
            )
        };

        let result = build_method_delegate_action(
            self.actions.len() + 1,
            (eff_canon_ref, eff_canon),
            (eff_dup_ref, eff_dup, eff_dup_sig),
            src,
        )
        .and_then(|action| self.commit(action));
        match result {
            Ok(()) => {
                self.delegated_to
                    .insert(UnitIdentity::from_ref(eff_dup_ref), eff_canon_ref.clone());
                self.rewritten.insert(UnitIdentity::from_ref(eff_dup_ref));
                self.impl_call_graphs
                    .entry(impl_key)
                    .or_default()
                    .entry(eff_dup_name)
                    .or_default()
                    .insert(eff_canon_name);
            }
            Err(detail) => self.not_auto(m, detail, scaffold),
        }
    }

    /// Anti-unify a literal-only divergent pair into a parameterized helper:
    /// - same-file same-module -> private helper before `canon`,
    /// - cross-file same-crate (with `extract_to`) -> `pub(crate)` helper in target module,
    /// - cross-crate (with `cross_crate` / `create_shared_crate`) -> `pub` helper in shared crate.
    fn parameterize(
        &mut self,
        canon: &FnSite<'_>,
        dup: &FnSite<'_>,
        max_params: usize,
    ) -> Result<(), String> {
        if canon.unit.repo != dup.unit.repo {
            return Err("functions live in different repositories".to_owned());
        }
        if self.is_read_only(canon.unit) || self.is_read_only(dup.unit) {
            return Err("refusing to parameterize read-only dependencies/repositories".to_owned());
        }
        let ids = identity_pair(canon.unit, dup.unit);
        if ids
            .iter()
            .any(|id| self.rewritten.contains(id) || self.removed.contains(id))
        {
            return Err("an earlier extraction already rewrites one of the functions".to_owned());
        }
        let au = match self.config.semantic_inference {
            SemanticInferencePolicy::Enabled => anti_unify_with_inferred(
                canon.src,
                canon.func,
                dup.func,
                max_params,
                &semantic::infer_literal_types(canon.func),
                &semantic::infer_literal_types(dup.func),
            )?,
            SemanticInferencePolicy::Disabled => {
                anti_unify(canon.src, canon.func, dup.func, max_params)?
            }
        };

        if canon.unit.path == dup.unit.path {
            if canon.module != dup.module {
                return Err("functions live in different modules of the same file".to_owned());
            }
            let key = (canon.unit.repo.clone(), canon.unit.path.clone());
            let mut file_idents = BTreeSet::new();
            idents_in(canon.file.to_token_stream(), &mut file_idents);
            let planned = self.helper_names.get(&key).cloned().unwrap_or_default();
            let name = helper_name(&canon.func.sig.ident, &file_idents, &planned);
            let action =
                build_parameterized_action(self.actions.len() + 1, canon, dup, &au, &name)?;
            self.commit(action)?;
            self.helper_names.entry(key).or_default().insert(name);
            self.delegated_to
                .insert(UnitIdentity::from_ref(dup.unit), canon.unit.clone());
            self.rewritten.extend(ids);
            return Ok(());
        }

        if !canon.module.is_empty() || !dup.module.is_empty() {
            return Err(
                "one or both functions are nested inside a submodule rather than top-level items"
                    .to_owned(),
            );
        }
        let (Some((prefix_a, _)), Some((prefix_b, _))) = (
            split_crate_src_prefix(&canon.unit.path),
            split_crate_src_prefix(&dup.unit.path),
        ) else {
            return Err("files do not share a standard `src/` crate layout".to_owned());
        };

        if prefix_a == prefix_b {
            let extract_to_raw = self.config.extract_to.as_deref().ok_or_else(|| {
                "functions live in different files (pass `--extract-to <module>` to parameterize cross-file)".to_owned()
            })?;
            let extract_to = resolve_extract_target(prefix_a, extract_to_raw);
            let mut target = GroupTarget::same_crate(&canon.unit.repo, prefix_a, &extract_to)?;
            target.kind = ExtractionActionKind::ParameterizedDelegate;
            return self.extract_parameterized_to_target(canon, dup, &au, &target);
        }

        if self.workspace.is_none() {
            return Err(
                "functions live in different workspace crates (enable `--cross-crate` or `--create-shared-crate` with workspace manifests)".to_owned(),
            );
        }
        match self.plan_cross_crate_parameterized_pair(canon, dup, &au) {
            CrossCrateOutcome::Planned => Ok(()),
            CrossCrateOutcome::Disabled => Err(
                "functions live in different workspace crates (enable `--cross-crate` or `--create-shared-crate`)".to_owned(),
            ),
            CrossCrateOutcome::Rejected(detail) => Err(detail),
        }
    }

    /// Reject `name` when an earlier action already planned a helper of that name in `key`.
    fn check_helper_name(&self, key: &SourceKey, name: &str) -> Result<(), String> {
        if self
            .helper_names
            .get(key)
            .is_some_and(|names| names.contains(name))
        {
            return Err(format!(
                "helper name `{name}` is already planned by an earlier extraction"
            ));
        }
        Ok(())
    }

    /// Lift the operator/method-only divergences of a same-module near-clone pair into
    /// closure parameters of one generic private helper.
    fn plan_closure_match(&mut self, m: &CloneMatch, max_params: usize) -> Result<(), String> {
        let (canonical_ref, duplicate_ref) = self
            .roots(m)
            .ok_or_else(|| "both functions already share a canonical root".to_owned())?;
        let (Some(canon), Some(dup)) = (self.site(&canonical_ref), self.site(&duplicate_ref))
        else {
            return Err(
                "one or both functions are not uniquely located module-level items".to_owned(),
            );
        };
        if !same_file(canon.unit, dup.unit) {
            return Err("functions live in different files".to_owned());
        }
        if canon.module != dup.module {
            return Err("functions live in different modules of the same file".to_owned());
        }
        if is_thin_delegation_wrapper(canon.func) && is_thin_delegation_wrapper(dup.func) {
            return Err("both functions are already thin delegation wrappers".to_owned());
        }
        let ids = identity_pair(canon.unit, dup.unit);
        if ids
            .iter()
            .any(|id| self.rewritten.contains(id) || self.removed.contains(id))
        {
            return Err("an earlier extraction already rewrites one of the functions".to_owned());
        }
        let cu = anti_unify_with_closures(canon.src, canon.file, canon.func, dup.func, max_params)?;
        let key = (canon.unit.repo.clone(), canon.unit.path.clone());
        self.check_helper_name(&key, &cu.helper_name)?;
        let edits = span_edits(
            canon.unit,
            &cu.edits,
            &format!(
                "Lift differing operations into closure helper `{}`",
                cu.helper_name
            ),
        );
        let preview_diff = checked_preview(&canon.unit.path, canon.src, &edits)?;
        let action = ExtractionAction {
            id: format!("extract-{}", self.next_seq()),
            kind: ExtractionActionKind::ClosureParameterizedDelegate,
            canonical: canon.unit.clone(),
            duplicate: dup.unit.clone(),
            summary: format!(
                "Closure-parameterize {}/{}::{} & {} -> {}({} closure parameter(s))",
                canon.unit.repo,
                canon.unit.path,
                canon.unit.symbol,
                dup.unit.symbol,
                cu.helper_name,
                cu.ops.len()
            ),
            edits,
            preview_diff,
        };
        self.commit(action)?;
        self.helper_names
            .entry(key)
            .or_default()
            .insert(cu.helper_name);
        self.delegated_to
            .insert(UnitIdentity::from_ref(dup.unit), canon.unit.clone());
        self.rewritten.extend(ids);
        Ok(())
    }

    /// Extract two identical inner blocks of same-file module-level functions into one
    /// private helper taking the captured locals.
    fn plan_block_match(&mut self, m: &CloneMatch) -> Result<(), String> {
        let (left, right) =
            if (m.left.start_line, m.left.end_line) <= (m.right.start_line, m.right.end_line) {
                (&m.left, &m.right)
            } else {
                (&m.right, &m.left)
            };
        let key = (left.repo.clone(), left.path.clone());
        let parsed: &'a BTreeMap<SourceKey, syn::File> = self.parsed_files;
        let sources: &'a BTreeMap<SourceKey, String> = self.sources;
        let (Some(file), Some(src)) = (parsed.get(&key), sources.get(&key)) else {
            return Err("source file unavailable or failed to parse".to_owned());
        };
        let (left_fn, left_span) = locate_block(file, src, left)?;
        let (right_fn, right_span) = locate_block(file, src, right)?;
        let (inferred_left, inferred_right) =
            if self.config.semantic_inference == SemanticInferencePolicy::Enabled {
                (
                    semantic::infer_literal_types(left_fn),
                    semantic::infer_literal_types(right_fn),
                )
            } else {
                (BTreeMap::new(), BTreeMap::new())
            };
        let literal_params = BlockLiteralParams {
            max_params: self.config.auto_parameterize.literal_max_params(),
            inferred_left: &inferred_left,
            inferred_right: &inferred_right,
        };
        let ex = plan_same_file_block_extraction_with_params(
            src,
            file,
            left_fn,
            left_span,
            right_fn,
            right_span,
            &literal_params,
        )?;
        self.check_helper_name(&key, &ex.helper_name)?;
        let edits = span_edits(
            left,
            &ex.edits,
            &format!("Extract shared block into helper `{}`", ex.helper_name),
        );
        let preview_diff = checked_preview(&left.path, src, &edits)?;
        let summary = if ex.literal_param_count > 0 {
            format!(
                "Extract block {}/{}::{} & {} -> {}({} capture(s), {} literal param(s))",
                left.repo,
                left.path,
                left.symbol,
                right.symbol,
                ex.helper_name,
                ex.captures.len(),
                ex.literal_param_count,
            )
        } else {
            format!(
                "Extract block {}/{}::{} & {} -> {}({} capture(s))",
                left.repo,
                left.path,
                left.symbol,
                right.symbol,
                ex.helper_name,
                ex.captures.len()
            )
        };
        let action = ExtractionAction {
            id: format!("extract-{}", self.next_seq()),
            kind: ExtractionActionKind::SubBlockExtract,
            canonical: left.clone(),
            duplicate: right.clone(),
            summary,
            edits,
            preview_diff,
        };
        self.commit(action)?;
        self.helper_names
            .entry(key)
            .or_default()
            .insert(ex.helper_name);
        Ok(())
    }

    /// `m` as an exact same-module clone of inherent methods on two different structs.
    fn cross_struct_pair(&self, m: &CloneMatch) -> Option<CrossStructPair> {
        if self.is_read_only(&m.left)
            || self.is_read_only(&m.right)
            || m.kind != UnitKind::Method
            || m.exact_ast_match != ExactMatchKind::ExactNormalizedAst
            || !same_file(&m.left, &m.right)
        {
            return None;
        }
        let file = self
            .parsed_files
            .get(&(m.left.repo.clone(), m.left.path.clone()))?;
        let left = find_impl_method(file, &m.left)?;
        let right = find_impl_method(file, &m.right)?;
        if left.imp.trait_.is_some() || right.imp.trait_.is_some() || left.module != right.module {
            return None;
        }
        if is_thin_delegation_block(&left.method.block)
            || is_thin_delegation_block(&right.method.block)
            || is_trivial_field_getter_block(&left.method.block)
            || is_trivial_field_getter_block(&right.method.block)
        {
            return None;
        }
        let (left_struct, right_struct) = (plain_self_ty(left.imp)?, plain_self_ty(right.imp)?);
        if left_struct == right_struct {
            return None;
        }
        let left_side = (&m.left, left.method, left_struct);
        let right_side = (&m.right, right.method, right_struct);
        let (a, b) = if m.left.start_line <= m.right.start_line {
            (left_side, right_side)
        } else {
            (right_side, left_side)
        };
        Some(CrossStructPair {
            module: left.module,
            struct_a: a.2,
            struct_b: b.2,
            method_a: a.1.sig.ident.to_string(),
            method_b: b.1.sig.ident.to_string(),
            unit_a: a.0.clone(),
            unit_b: b.0.clone(),
        })
    }

    /// Group exact cross-struct method clones by struct pair and extract every pair with
    /// two or more same-named methods into a shared trait. Returns the handled matches.
    fn plan_cross_struct_traits(&mut self, report: &AnalysisReport) -> BTreeSet<usize> {
        let mut handled = BTreeSet::new();
        if self.config.method_extraction != MethodExtraction::CrossStructAndTrait {
            return handled;
        }
        type GroupKey = (String, String, Vec<String>, String, String);
        let mut groups: BTreeMap<GroupKey, Vec<(usize, CrossStructPair)>> = BTreeMap::new();
        for idx in earliest_site_order(report) {
            let Some(pair) = self.cross_struct_pair(&report.matches[idx]) else {
                continue;
            };
            let (lo, hi) = if pair.struct_a <= pair.struct_b {
                (pair.struct_a.clone(), pair.struct_b.clone())
            } else {
                (pair.struct_b.clone(), pair.struct_a.clone())
            };
            let key = (
                pair.unit_a.repo.clone(),
                pair.unit_a.path.clone(),
                pair.module.clone(),
                lo,
                hi,
            );
            groups.entry(key).or_default().push((idx, pair));
        }
        let sources: &'a BTreeMap<SourceKey, String> = self.sources;
        for ((repo, path, module, _, _), pairs) in &groups {
            if pairs.len() < 2 {
                continue;
            }
            let Some((_, first)) = pairs.iter().min_by_key(|(_, p)| p.unit_a.start_line) else {
                continue;
            };
            let mut names: Vec<&str> = Vec::new();
            let mut members: Vec<usize> = Vec::new();
            for (idx, p) in pairs {
                if p.method_a == p.method_b && !names.contains(&p.method_a.as_str()) {
                    names.push(&p.method_a);
                    members.push(*idx);
                }
            }
            let key = (repo.clone(), path.clone());
            let Some(src) = sources.get(&key) else {
                continue;
            };
            if names.len() < 2 {
                continue;
            }
            let target = CrossStructTarget {
                repo,
                path,
                src,
                module,
                struct_a: &first.struct_a,
                struct_b: &first.struct_b,
            };
            let Ok(plan) = plan_cross_struct_trait_extract(&target, &names) else {
                continue;
            };
            if self.check_helper_name(&key, &plan.generated).is_err() {
                continue;
            }
            let generated = plan.generated.clone();
            let action = build_cross_struct_action(
                self.next_seq(),
                ExtractionActionKind::CrossStructTraitExtract,
                (&first.unit_a, &first.unit_b),
                src,
                plan,
            );
            if self.commit(action).is_err() {
                continue;
            }
            self.helper_names.entry(key).or_default().insert(generated);
            for (idx, p) in pairs {
                if members.contains(idx) {
                    self.rewritten.insert(UnitIdentity::from_ref(&p.unit_a));
                    self.rewritten.insert(UnitIdentity::from_ref(&p.unit_b));
                }
            }
            handled.extend(members);
        }
        handled
    }

    /// Extract one cross-struct method clone into a free helper over the shared fields,
    /// falling back to a `MethodWithReceiver` plan.
    fn plan_field_helper_match(&mut self, m: &CloneMatch, pair: &CrossStructPair) {
        if let Err(why) = self.try_field_helper(pair) {
            self.manual_method(m, Some(&why));
        }
    }

    fn try_field_helper(&mut self, pair: &CrossStructPair) -> Result<(), String> {
        let key = (pair.unit_a.repo.clone(), pair.unit_a.path.clone());
        let sources: &'a BTreeMap<SourceKey, String> = self.sources;
        let src = sources
            .get(&key)
            .ok_or_else(|| "source file unavailable".to_owned())?;
        let target = CrossStructTarget {
            repo: &key.0,
            path: &key.1,
            src,
            module: &pair.module,
            struct_a: &pair.struct_a,
            struct_b: &pair.struct_b,
        };
        let plan = plan_cross_struct_field_helper(&target, &pair.method_a, &pair.method_b)?;
        self.check_helper_name(&key, &plan.generated)?;
        let generated = plan.generated.clone();
        let action = build_cross_struct_action(
            self.next_seq(),
            ExtractionActionKind::CrossStructFieldHelper,
            (&pair.unit_a, &pair.unit_b),
            src,
            plan,
        );
        self.commit(action)?;
        self.helper_names.entry(key).or_default().insert(generated);
        self.rewritten.insert(UnitIdentity::from_ref(&pair.unit_a));
        self.rewritten.insert(UnitIdentity::from_ref(&pair.unit_b));
        Ok(())
    }

    /// Whether delegating `dup -> canon` preserves acyclicity in `key`'s intra-file
    /// call graph (Theorem 2 of `VeinAcyclicity.lean`).
    fn file_delegation_is_acyclic(&self, key: &SourceKey, dup: &str, canon: &str) -> bool {
        let dup_key = dup.to_owned();
        let canon_key = canon.to_owned();
        match self.file_call_graphs.get(key) {
            Some(graph) => adj_delegation_is_acyclic(graph, &dup_key, &canon_key),
            None => dup != canon,
        }
    }

    /// Whether `from` transitively reaches `target` in `key`'s intra-file call graph
    /// (existing direct calls ∪ planned same-file delegations).
    fn file_call_reaches(&self, key: &SourceKey, from: &str, target: &str) -> bool {
        let from_key = from.to_owned();
        let target_key = target.to_owned();
        self.file_call_graphs
            .get(key)
            .is_some_and(|graph| adj_can_reach(graph, &from_key, &target_key))
    }

    /// Whether delegating `dup -> canon` preserves acyclicity in `impl_key`'s
    /// intra-`impl` method call graph (Theorem 2 of `VeinAcyclicity.lean`).
    fn impl_delegation_is_acyclic(
        &self,
        impl_key: &(SourceKey, (usize, usize)),
        dup: &str,
        canon: &str,
    ) -> bool {
        let dup_key = dup.to_owned();
        let canon_key = canon.to_owned();
        match self.impl_call_graphs.get(impl_key) {
            Some(graph) => adj_delegation_is_acyclic(graph, &dup_key, &canon_key),
            None => dup != canon,
        }
    }

    /// Whether `from` transitively reaches `target` in `impl_key`'s intra-`impl` method
    /// call graph (existing calls ∪ planned same-`impl` delegations).
    fn impl_call_reaches(
        &self,
        impl_key: &(SourceKey, (usize, usize)),
        from: &str,
        target: &str,
    ) -> bool {
        let from_key = from.to_owned();
        let target_key = target.to_owned();
        self.impl_call_graphs
            .get(impl_key)
            .is_some_and(|graph| adj_can_reach(graph, &from_key, &target_key))
    }

    /// Whether a same-file / same-impl pair `(canon, dup)` may safely flip direction to
    /// delegate `canon -> dup` instead of `dup -> canon`.
    fn can_flip_same_file(&self, canon: &CodeUnitRef, dup: &CodeUnitRef) -> bool {
        let canon_id = UnitIdentity::from_ref(canon);
        let dup_id = UnitIdentity::from_ref(dup);
        !self.rewritten.contains(&canon_id)
            && !self.removed.contains(&canon_id)
            && !self.removed.contains(&dup_id)
            && !self.delegated_to.contains_key(&canon_id)
            && !self.is_delegation_target(canon)
    }

    /// Whether `site` is already a thin delegation wrapper calling into the configured
    /// `extract_to` target module (`crate::<target>::<fn>`, `<target>::<fn>`,
    /// `::<dep>::<target>::<fn>`, or `self::<fn>` inside the target file itself).
    fn is_thin_wrapper_to_extract_target(&self, site: &FnSite<'_>) -> bool {
        let Some(extract_to_raw) = self.config.extract_to.as_deref() else {
            return false;
        };
        let Some(callee) = thin_delegation_callee(site.func) else {
            return false;
        };
        let segs: Vec<String> = callee
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let Some((prefix, _)) = split_crate_src_prefix(&site.unit.path) else {
            return false;
        };
        let extract_to = resolve_extract_target(prefix, extract_to_raw);
        if site.unit.path == extract_to
            && callee.leading_colon.is_none()
            && segs.len() == 2
            && segs[0] == "self"
        {
            return true;
        }
        let Some(target_segs) = module_path_from_crate_file(prefix, &extract_to) else {
            return false;
        };
        if segs.len() == target_segs.len() + 2 && segs[1..1 + target_segs.len()] == target_segs[..]
        {
            return true;
        }
        segs.len() == target_segs.len() + 1 && segs[..target_segs.len()] == target_segs[..]
    }

    /// Whether `start` or any function syntactically reachable from `start` in `key`
    /// contains an indirect call (fn pointer, closure/local/field callee, or unknown macro).
    fn file_has_reachable_indirect_call(&self, key: &SourceKey, start: &str) -> bool {
        let Some(indirect_fns) = self.file_indirect_calls.get(key) else {
            return false;
        };
        if indirect_fns.is_empty() {
            return false;
        }
        indirect_fns
            .iter()
            .any(|w| w == start || self.file_call_reaches(key, start, w))
    }

    /// Whether `target` or any function that syntactically reaches `target` in `key`
    /// has its address taken as a value expression in `file`.
    fn file_has_address_taken_reaching(
        &self,
        key: &SourceKey,
        file: &syn::File,
        target: &str,
    ) -> bool {
        if is_fn_address_taken(file, target) {
            return true;
        }
        let Some(graph) = self.file_call_graphs.get(key) else {
            return false;
        };
        graph.keys().any(|caller| {
            caller != target
                && self.file_call_reaches(key, caller, target)
                && is_fn_address_taken(file, caller)
        })
    }

    /// Conservative indirect-call cycle check refining Theorem B2
    /// (`VeinRatchetAndCalls.conservative_indirect_call_preserves_runtime_acyclic`):
    /// returns `true` when delegating `dup -> canon` could close a hidden runtime cycle
    /// because `canon` (or a transitive callee) makes an indirect call while `dup` (or a
    /// transitive caller reaching `dup`) has its address taken.
    fn file_has_potential_indirect_cycle(
        &self,
        key: &SourceKey,
        file: &syn::File,
        dup: &str,
        canon: &str,
    ) -> bool {
        self.file_has_reachable_indirect_call(key, canon)
            && self.file_has_address_taken_reaching(key, file, dup)
    }

    /// Same-module strict clone: check the intra-file call graph to guarantee acyclicity
    /// (Theorem 2 of `VeinAcyclicity.lean` and Theorem B2 of `VeinRatchetAndCalls.lean`),
    /// including the conservative indirect-call / address-taken guard, flipping direction
    /// when safe or failing closed, then inline or delegate the duplicate's body.
    fn rewrite_same_file(&mut self, canon: &FnSite<'_>, dup: &FnSite<'_>) -> Result<(), String> {
        let key = (canon.unit.repo.clone(), canon.unit.path.clone());
        let canon_sym = canon.unit.symbol.as_str();
        let dup_sym = dup.unit.symbol.as_str();
        let direct_cycle = !self.file_delegation_is_acyclic(&key, dup_sym, canon_sym);
        let indirect_cycle = !direct_cycle
            && self.file_has_potential_indirect_cycle(&key, canon.file, dup_sym, canon_sym);
        if direct_cycle || indirect_cycle {
            let dup_reaches_canon = self.file_call_reaches(&key, dup_sym, canon_sym);
            let flip_direct_ok =
                !dup_reaches_canon && self.file_delegation_is_acyclic(&key, canon_sym, dup_sym);
            let flip_indirect_ok =
                !self.file_has_potential_indirect_cycle(&key, canon.file, canon_sym, dup_sym);
            if flip_direct_ok && flip_indirect_ok && self.can_flip_same_file(canon.unit, dup.unit) {
                return self.commit_same_file_rewrite(dup, canon);
            }
            if direct_cycle {
                let extra = if dup_reaches_canon {
                    format!(" and `{dup_sym}` already reaches `{canon_sym}`")
                } else if !flip_indirect_ok {
                    format!(
                        " and flipping to `{canon_sym} -> {dup_sym}` risks a potential indirect-call / function-pointer cycle"
                    )
                } else {
                    " and delegation direction cannot be flipped safely".to_owned()
                };
                return Err(format!(
                    "delegating `{dup_sym}` to `{canon_sym}` would introduce a mutual-recursion / delegation cycle in the call graph (`{canon_sym}` already reaches `{dup_sym}`{extra})"
                ));
            }
            let extra = if dup_reaches_canon {
                format!(" and `{dup_sym}` already reaches `{canon_sym}`")
            } else if !flip_indirect_ok {
                format!(
                    " and flipping to `{canon_sym} -> {dup_sym}` also risks a potential indirect-call / function-pointer cycle"
                )
            } else {
                " and delegation direction cannot be flipped safely".to_owned()
            };
            return Err(format!(
                "delegating `{dup_sym}` to `{canon_sym}` risks a potential indirect-call / function-pointer cycle (`{dup_sym}` or a caller reaching it has its address taken while `{canon_sym}` reaches an indirect call{extra})"
            ));
        }
        self.commit_same_file_rewrite(canon, dup)
    }

    /// Emit and record a validated same-file inline or delegation rewrite `dup -> canon`.
    fn commit_same_file_rewrite(
        &mut self,
        canon: &FnSite<'_>,
        dup: &FnSite<'_>,
    ) -> Result<(), String> {
        if self.removed.contains(&UnitIdentity::from_ref(canon.unit)) {
            return Err(format!(
                "canonical function `{}` was removed by an earlier inlining action",
                canon.unit.symbol
            ));
        }
        let seq = self.actions.len() + 1;
        let mut result = Err(String::new());
        if self.config.inline_private.inlines_same_file() && !self.is_delegation_target(dup.unit) {
            result = build_inline_action(seq, canon, dup).and_then(|a| self.commit(a));
        }
        if result.is_err() {
            result = build_same_file_delegate_action(seq, canon, dup).and_then(|a| self.commit(a));
        }
        result?;
        let key = (canon.unit.repo.clone(), canon.unit.path.clone());
        self.file_call_graphs
            .entry(key)
            .or_default()
            .entry(dup.unit.symbol.clone())
            .or_default()
            .insert(canon.unit.symbol.clone());
        self.delegated_to
            .insert(UnitIdentity::from_ref(dup.unit), canon.unit.clone());
        self.rewritten.insert(UnitIdentity::from_ref(dup.unit));
        Ok(())
    }

    fn plan_exact_pair(
        &mut self,
        m: &CloneMatch,
        canonical_ref: &CodeUnitRef,
        duplicate_ref: &CodeUnitRef,
    ) {
        let canon_key = (canonical_ref.repo.clone(), canonical_ref.path.clone());
        let dup_key = (duplicate_ref.repo.clone(), duplicate_ref.path.clone());
        let files_available = [&canon_key, &dup_key]
            .iter()
            .all(|k| self.parsed_files.contains_key(*k) && self.sources.contains_key(*k));
        if !files_available {
            return self.manual(
                m,
                ManualPlanReason::NotAutoExtractable {
                    detail: "source file unavailable or failed to parse".to_owned(),
                },
                None,
                "Inspect and refactor manually.".to_owned(),
            );
        }

        let (Some(canon), Some(dup)) = (self.site(canonical_ref), self.site(duplicate_ref)) else {
            return self.manual(
                m,
                ManualPlanReason::NotAutoExtractable {
                    detail: "one or both functions are nested inside a block or an ambiguous module rather than module-level items".to_owned(),
                },
                None,
                "Move nested helper to module scope before extracting.".to_owned(),
            );
        };
        // Terminal-delegation / Lyapunov guard: refuse to re-extract thin forwarding
        // wrappers into wrappers-of-wrappers (ensuring 2-pass idempotency and termination).
        if (is_thin_delegation_wrapper(canon.func) && is_thin_delegation_wrapper(dup.func))
            || self.is_thin_wrapper_to_extract_target(&canon)
            || self.is_thin_wrapper_to_extract_target(&dup)
        {
            return;
        }
        let scaffold = format_signature_scaffold(canon.func);

        let canon_consts = site_primitive_consts(&canon);
        let dup_consts = site_primitive_consts(&dup);
        match check_semantic_equivalence(
            canon.func,
            &canon.env.pattern_env(),
            &canon_consts,
            dup.func,
            &dup.env.pattern_env(),
            &dup_consts,
        ) {
            EquivalenceCheck::StrictMatch => {}
            EquivalenceCheck::LiteralOnlyDivergence(diffs) => {
                let diff_summary = diffs
                    .iter()
                    .take(4)
                    .map(|(l, r)| format!("{l} vs {r}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let mut guidance = format!(
                    "Identical AST except literals ({diff_summary}): extract a shared helper parameterized over the differing literal values."
                );
                if let Some(max_params) = self.config.auto_parameterize.literal_max_params() {
                    match self.parameterize(&canon, &dup, max_params) {
                        Ok(()) => return,
                        Err(why) => {
                            guidance.push_str(&format!(" Auto-parameterization skipped: {why}."));
                        }
                    }
                }
                return self.manual(
                    m,
                    ManualPlanReason::LiteralDivergence {
                        differing_literals: diffs,
                    },
                    Some(scaffold),
                    guidance,
                );
            }
            EquivalenceCheck::NotEquivalent(reason) => {
                return self.manual(
                    m,
                    ManualPlanReason::NotAutoExtractable {
                        detail: reason.clone(),
                    },
                    Some(scaffold),
                    format!("Skipped auto-rewrite ({reason}); review and extract manually."),
                );
            }
        }

        // Case 1: Same file -> rewrite duplicate body to delegate to canonical function
        // (or, when allowed, redirect calls to a private duplicate and delete it).
        if canon.unit.path == dup.unit.path {
            if canon.module != dup.module {
                return self.not_auto(
                    m,
                    "functions live in different modules of the same file".to_owned(),
                    Some(scaffold),
                );
            }
            if let Err(detail) = self.rewrite_same_file(&canon, &dup) {
                self.not_auto(m, detail, Some(scaffold));
            }
            return;
        }
        if !canon.module.is_empty() || !dup.module.is_empty() {
            return self.manual(
                m,
                ManualPlanReason::NotAutoExtractable {
                    detail: "one or both functions are nested inside a submodule rather than top-level items".to_owned(),
                },
                Some(scaffold),
                "Move nested helper to module scope before extracting.".to_owned(),
            );
        }

        // Case 2: Different files in the same repo.
        let (Some((prefix_a, _)), Some((prefix_b, _))) = (
            split_crate_src_prefix(&canon.unit.path),
            split_crate_src_prefix(&dup.unit.path),
        ) else {
            return self.manual(
                m,
                ManualPlanReason::CrossCrateOrCrossRepo,
                Some(scaffold),
                "Files do not share a standard `src/` crate layout; extract manually.".to_owned(),
            );
        };
        if prefix_a != prefix_b {
            if self.workspace.is_some() {
                match self.plan_cross_crate_pair(canonical_ref, duplicate_ref) {
                    CrossCrateOutcome::Planned => return,
                    CrossCrateOutcome::Disabled => {}
                    CrossCrateOutcome::Rejected(detail) => {
                        self.manual(
                            m,
                            ManualPlanReason::NotAutoExtractable {
                                detail: detail.clone(),
                            },
                            Some(scaffold),
                            format!("Skipped cross-crate auto-extract ({detail})."),
                        );
                        return;
                    }
                }
            }
            return self.manual(
                m,
                ManualPlanReason::CrossCrateOrCrossRepo,
                Some(scaffold),
                format!(
                    "Functions are in different workspace crates (`{prefix_a}` vs `{prefix_b}`): extract into a shared crate."
                ),
            );
        }

        let Some(extract_to_raw) = self.config.extract_to.as_deref() else {
            let suggested_target = format!("{prefix_a}src/vein_shared.rs");
            return self.manual(
                m,
                ManualPlanReason::CrossFileNeedsTargetModule {
                    suggested_extract_to: suggested_target.clone(),
                },
                Some(scaffold),
                format!(
                    "Strict alpha-equivalent clone across files in the same crate; re-run with `--extract-to {suggested_target}` to auto-extract."
                ),
            );
        };

        let extract_to = resolve_extract_target(prefix_a, extract_to_raw);
        let members = [canonical_ref.clone(), duplicate_ref.clone()];
        let result = GroupTarget::same_crate(&canonical_ref.repo, prefix_a, &extract_to)
            .and_then(|target| self.extract_group(&members, &target, GroupMode::Pair));
        if let Err(detail) = result {
            self.manual(
                m,
                ManualPlanReason::NotAutoExtractable {
                    detail: detail.clone(),
                },
                Some(scaffold),
                format!("Skipped cross-file auto-extract ({detail})."),
            );
        }
    }
}

/// An exact same-module clone of inherent methods on two different structs; side `a` is
/// declared first.
struct CrossStructPair {
    module: Vec<String>,
    struct_a: String,
    struct_b: String,
    method_a: String,
    method_b: String,
    unit_a: CodeUnitRef,
    unit_b: CodeUnitRef,
}

fn same_file(a: &CodeUnitRef, b: &CodeUnitRef) -> bool {
    a.repo == b.repo && a.path == b.path
}

/// The bare struct name of an `impl` block's self type (`impl Foo`), if it is one.
fn plain_self_ty(imp: &syn::ItemImpl) -> Option<String> {
    match imp.self_ty.as_ref() {
        syn::Type::Path(p) if p.qself.is_none() => p.path.get_ident().map(ToString::to_string),
        _ => None,
    }
}

/// `ReplaceSpan` file edits of `unit`'s file from `(start, end, replacement)` byte edits.
fn span_edits(
    unit: &CodeUnitRef,
    edits: &[(usize, usize, String)],
    description: &str,
) -> Vec<FileEdit> {
    edits
        .iter()
        .map(|(start, end, replacement)| FileEdit {
            repo: unit.repo.clone(),
            path: unit.path.clone(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: *start,
            end_byte: *end,
            replacement: replacement.clone(),
            description: description.to_owned(),
        })
        .collect()
}

fn build_cross_struct_action(
    seq: usize,
    kind: ExtractionActionKind,
    (canonical, duplicate): (&CodeUnitRef, &CodeUnitRef),
    src: &str,
    plan: CrossStructPlan,
) -> ExtractionAction {
    ExtractionAction {
        id: format!("extract-{seq}"),
        kind,
        canonical: canonical.clone(),
        duplicate: duplicate.clone(),
        preview_diff: render_unified_diff(&canonical.path, src, &plan.rewritten),
        summary: plan.summary,
        edits: plan.edits,
    }
}

/// Every module-level function of `items` (recursing into inline modules) with its
/// `mod::path::name` symbol.
fn collect_module_fns<'f>(
    items: &'f [syn::Item],
    module: &mut Vec<String>,
    out: &mut Vec<(String, &'f syn::ItemFn)>,
) {
    for item in items {
        match item {
            syn::Item::Fn(f) => {
                let mut path = module.clone();
                path.push(f.sig.ident.to_string());
                out.push((path.join("::"), f));
            }
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    module.push(m.ident.to_string());
                    collect_module_fns(inner, module, out);
                    module.pop();
                }
            }
            _ => {}
        }
    }
}

/// Statement-position block expressions of one kind spanning exactly `lines`.
struct BlockStmtFinder<'ast, 'k> {
    kind: &'k str,
    lines: (usize, usize),
    found: Vec<&'ast syn::Expr>,
}

impl<'ast> syn::visit::Visit<'ast> for BlockStmtFinder<'ast, '_> {
    fn visit_stmt(&mut self, stmt: &'ast syn::Stmt) {
        if let syn::Stmt::Expr(expr, _) = stmt
            && crate::blocks::block_kind(expr) == Some(self.kind)
            && node_pos_span(expr).is_some_and(|(start, end)| (start.0, end.0) == self.lines)
        {
            self.found.push(expr);
        }
        syn::visit::visit_stmt(self, stmt);
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}
}

/// The module-level function enclosing block unit `u` (symbol
/// `<fn symbol>#<kind>@L<start>-L<end>`) and the exact byte span of its statement-position
/// block expression.
fn locate_block<'f>(
    file: &'f syn::File,
    src: &str,
    u: &CodeUnitRef,
) -> Result<(&'f syn::ItemFn, (usize, usize)), String> {
    let (enclosing, rest) = u
        .symbol
        .rsplit_once('#')
        .ok_or_else(|| format!("block unit `{}` names no enclosing function", u.symbol))?;
    let kind = rest.split('@').next().unwrap_or(rest);
    let mut fns = Vec::new();
    collect_module_fns(&file.items, &mut Vec::new(), &mut fns);
    let candidates: Vec<&syn::ItemFn> = fns
        .into_iter()
        .filter(|(symbol, f)| {
            symbol == enclosing
                && node_pos_span(*f)
                    .is_some_and(|(start, end)| start.0 <= u.start_line && u.end_line <= end.0)
        })
        .map(|(_, f)| f)
        .collect();
    let [func] = candidates.as_slice() else {
        return Err(format!(
            "enclosing function `{enclosing}` of block `{}` is not a unique module-level function",
            u.symbol
        ));
    };
    let mut finder = BlockStmtFinder {
        kind,
        lines: (u.start_line, u.end_line),
        found: Vec::new(),
    };
    syn::visit::Visit::visit_block(&mut finder, &func.block);
    let [expr] = finder.found.as_slice() else {
        return Err(format!(
            "block `{}` is not a unique statement-position `{kind}` expression",
            u.symbol
        ));
    };
    Ok((func, node_byte_span(src, *expr)?))
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct UnitIdentity {
    repo: String,
    path: String,
    symbol: String,
    start_line: usize,
}

impl UnitIdentity {
    pub(super) fn from_ref(u: &CodeUnitRef) -> Self {
        Self {
            repo: u.repo.clone(),
            path: u.path.clone(),
            symbol: u.symbol.clone(),
            start_line: u.start_line,
        }
    }
}

fn resolve_root(
    unit: &CodeUnitRef,
    delegated_to: &BTreeMap<UnitIdentity, CodeUnitRef>,
) -> CodeUnitRef {
    let mut current = unit.clone();
    let mut visited = BTreeSet::new();
    while visited.insert(UnitIdentity::from_ref(&current)) {
        match delegated_to.get(&UnitIdentity::from_ref(&current)) {
            Some(parent) => current = parent.clone(),
            None => break,
        }
    }
    current
}

fn choose_canonical_and_duplicate(
    left: &CodeUnitRef,
    right: &CodeUnitRef,
    parsed_files: &BTreeMap<SourceKey, syn::File>,
) -> (CodeUnitRef, CodeUnitRef) {
    let left_vis = visibility_rank(left, parsed_files);
    let right_vis = visibility_rank(right, parsed_files);
    if right_vis > left_vis {
        return (right.clone(), left.clone());
    }
    if left_vis > right_vis {
        return (left.clone(), right.clone());
    }

    // Stable tie-breaker: earlier path, then earlier line.
    if (right.path.as_str(), right.start_line) < (left.path.as_str(), left.start_line) {
        (right.clone(), left.clone())
    } else {
        (left.clone(), right.clone())
    }
}

pub(super) fn visibility_rank(
    u: &CodeUnitRef,
    parsed_files: &BTreeMap<SourceKey, syn::File>,
) -> u8 {
    let vis = parsed_files
        .get(&(u.repo.clone(), u.path.clone()))
        .and_then(|file| unit_visibility(file, u));
    match vis {
        Some(syn::Visibility::Public(_)) => 2,
        Some(syn::Visibility::Restricted(_)) => 1,
        Some(syn::Visibility::Inherited) | None => 0,
    }
}

fn format_signature_scaffold(func: &syn::ItemFn) -> String {
    func.sig.to_token_stream().to_string()
}

/// Unambiguous, non-`cfg` primitive `const` definitions in `site`'s enclosing module.
pub(super) fn site_primitive_consts(site: &FnSite<'_>) -> PrimitiveConstMap {
    if site.module.is_empty() {
        collect_primitive_consts(&site.file.items)
    } else if let Some(items) = module_items(site.file, &site.module) {
        collect_primitive_consts(items)
    } else {
        PrimitiveConstMap::new()
    }
}

/// Call `target_path` with an explicit ordered argument list (used for constant-argument
/// delegation where bound constants may appear in any parameter slot).
pub(super) fn build_delegation_call_with_args(
    target_path: &str,
    sig: &syn::Signature,
    ordered_args: &[String],
) -> Result<String, String> {
    let args = ordered_args.join(", ");

    let type_or_const_generics: Vec<String> = sig
        .generics
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Type(t) => Some(t.ident.to_string()),
            syn::GenericParam::Const(c) => Some(c.ident.to_string()),
            syn::GenericParam::Lifetime(_) => None,
        })
        .collect();

    let turbofish = if type_or_const_generics.is_empty() {
        String::new()
    } else if has_impl_trait_in_inputs(sig) {
        return Err(
            "function combines explicit generic parameters with `impl Trait` parameters".to_owned(),
        );
    } else {
        format!("::<{}>", type_or_const_generics.join(", "))
    };

    let mut expr = format!("{target_path}{turbofish}({args})");
    if sig.unsafety.is_some() {
        expr = format!("unsafe {{ {expr} }}");
    }
    if sig.asyncness.is_some() {
        expr = format!("{expr}.await");
    }
    Ok(expr)
}

/// Call `target_path` with `leading_args`, forwarding every parameter of `sig`, followed
/// by `extra_args`.
pub(super) fn build_delegation_call(
    target_path: &str,
    sig: &syn::Signature,
    leading_args: &[&str],
    extra_args: &[String],
) -> Result<String, String> {
    let params = extract_simple_params(sig)?;
    let ordered: Vec<String> = leading_args
        .iter()
        .map(|s| (*s).to_owned())
        .chain(params.into_iter().map(|(name, _)| name))
        .chain(extra_args.iter().cloned())
        .collect();
    build_delegation_call_with_args(target_path, sig, &ordered)
}

/// Build edits delegating a function (`sig` + `block`) to `call_expr`, stripping any
/// now-unused `mut` binding qualifiers from forwarding parameters.
pub(super) fn delegate_fn_edits(
    unit: &CodeUnitRef,
    src: &str,
    sig: &syn::Signature,
    block: &syn::Block,
    call_expr: &str,
    description: String,
) -> Result<Vec<FileEdit>, String> {
    let strip_self_mut = !call_expr.contains("&mut self");
    let mut edits = super::edits::strip_unused_mut_param_edits(
        &unit.repo,
        &unit.path,
        src,
        sig,
        strip_self_mut,
    );
    edits.push(delegate_body_edit(
        unit,
        src,
        block,
        call_expr,
        description,
    )?);
    Ok(edits)
}

/// Build an edit replacing `block` (the body of `unit` in `src`) with a single call.
pub(super) fn delegate_body_edit(
    unit: &CodeUnitRef,
    src: &str,
    block: &syn::Block,
    call_expr: &str,
    description: String,
) -> Result<FileEdit, String> {
    let (start_byte, end_byte) = block_byte_span(src, block)?;
    let indent = line_indent_at_offset(src, start_byte);
    Ok(FileEdit {
        repo: unit.repo.clone(),
        path: unit.path.clone(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement: format!("{{\n{indent}    {call_expr}\n{indent}}}"),
        description,
    })
}

/// Apply single-file `edits` to `src`, require the result to parse, and render the diff.
pub(super) fn checked_preview(path: &str, src: &str, edits: &[FileEdit]) -> Result<String, String> {
    let refs: Vec<&FileEdit> = edits.iter().collect();
    let updated = apply_file_edits(Some(src), &refs)?;
    syn::parse_file(&updated).map_err(|e| format!("rewritten `{path}` does not parse: {e}"))?;
    Ok(render_unified_diff(path, src, &updated))
}

fn build_same_file_delegate_action(
    seq: usize,
    canonical: &FnSite<'_>,
    duplicate: &FnSite<'_>,
) -> Result<ExtractionAction, String> {
    // `self::` always names the module-level function, even when a parameter of the
    // duplicate shadows the canonical function's name (`fn b(a: u8) { self::a(a) }`).
    let call_expr = build_delegation_call(
        &format!("self::{}", canonical.func.sig.ident),
        &duplicate.func.sig,
        &[],
        &[],
    )?;
    let mut edits = delegate_fn_edits(
        duplicate.unit,
        duplicate.src,
        &duplicate.func.sig,
        &duplicate.func.block,
        &call_expr,
        format!(
            "Delegate `{}` body to `{}`",
            duplicate.unit.symbol, canonical.unit.symbol
        ),
    )?;
    let body_span = block_byte_span(duplicate.src, &duplicate.func.block)?;
    edits.extend(prune_unused_after_delegation(
        &duplicate.unit.repo,
        &duplicate.unit.path,
        duplicate.src,
        &edits,
        &[body_span],
    ));
    let preview_diff = checked_preview(&duplicate.unit.path, duplicate.src, &edits)?;

    Ok(ExtractionAction {
        id: format!("extract-{seq}"),
        kind: ExtractionActionKind::SameFileDelegate,
        canonical: canonical.unit.clone(),
        duplicate: duplicate.unit.clone(),
        summary: format!(
            "Delegate {}/{}::{} -> {}",
            duplicate.unit.repo, duplicate.unit.path, duplicate.unit.symbol, canonical.unit.symbol
        ),
        edits,
        preview_diff,
    })
}

/// Insert a private helper `name` (the canonical body with literal holes) before the
/// canonical function and make both functions delegate to it with their own literals.
fn build_parameterized_action(
    seq: usize,
    canonical: &FnSite<'_>,
    duplicate: &FnSite<'_>,
    au: &AntiUnification,
    name: &str,
) -> Result<ExtractionAction, String> {
    let src = canonical.src;
    let func = canonical.func;
    let insert_at = fn_item_start_byte(src, &func.attrs, &func.vis, &func.sig)?;
    let indent = line_indent_at_offset(src, insert_at);
    let helper = render_helper(src, func, name, au, &indent)?;
    let path = format!("self::{name}");
    let canon_call = build_delegation_call(&path, &func.sig, &[], &au.left_args())?;
    let dup_call = build_delegation_call(&path, &duplicate.func.sig, &[], &au.right_args())?;

    let mut edits = vec![FileEdit {
        repo: canonical.unit.repo.clone(),
        path: canonical.unit.path.clone(),
        kind: FileEditKind::ReplaceSpan,
        start_byte: insert_at,
        end_byte: insert_at,
        replacement: format!("{helper}\n\n{indent}"),
        description: format!(
            "Insert parameterized helper `{name}` before `{}`",
            canonical.unit.symbol
        ),
    }];
    edits.extend(delegate_fn_edits(
        canonical.unit,
        src,
        &func.sig,
        &func.block,
        &canon_call,
        format!("Delegate `{}` to `{name}`", canonical.unit.symbol),
    )?);
    edits.extend(delegate_fn_edits(
        duplicate.unit,
        duplicate.src,
        &duplicate.func.sig,
        &duplicate.func.block,
        &dup_call,
        format!("Delegate `{}` to `{name}`", duplicate.unit.symbol),
    )?);
    let preview_diff = checked_preview(&canonical.unit.path, src, &edits)?;
    Ok(ExtractionAction {
        id: format!("extract-{seq}"),
        kind: ExtractionActionKind::ParameterizedDelegate,
        canonical: canonical.unit.clone(),
        duplicate: duplicate.unit.clone(),
        summary: format!(
            "Parameterize {}/{}::{} & {} -> {name}({} literal parameter(s))",
            canonical.unit.repo,
            canonical.unit.path,
            canonical.unit.symbol,
            duplicate.unit.symbol,
            au.holes.len()
        ),
        edits,
        preview_diff,
    })
}

/// Redirect every direct call of the private duplicate to the canonical function and
/// delete the duplicate's definition.
fn build_inline_action(
    seq: usize,
    canonical: &FnSite<'_>,
    duplicate: &FnSite<'_>,
) -> Result<ExtractionAction, String> {
    let plan = plan_private_inline(
        duplicate.src,
        duplicate.file,
        &duplicate.module,
        canonical.func,
        duplicate.func,
    )?;
    let edit = |start_byte, end_byte, replacement: String, description: String| FileEdit {
        repo: duplicate.unit.repo.clone(),
        path: duplicate.unit.path.clone(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement,
        description,
    };
    let mut edits: Vec<FileEdit> = plan
        .call_sites
        .iter()
        .map(|&(start, end)| {
            edit(
                start,
                end,
                plan.target.clone(),
                format!(
                    "Call `{}` instead of `{}`",
                    canonical.unit.symbol, duplicate.unit.symbol
                ),
            )
        })
        .collect();
    edits.push(edit(
        plan.delete.0,
        plan.delete.1,
        String::new(),
        format!("Remove private duplicate `{}`", duplicate.unit.symbol),
    ));
    let preview_diff = checked_preview(&duplicate.unit.path, duplicate.src, &edits)?;
    Ok(ExtractionAction {
        id: format!("extract-{seq}"),
        kind: ExtractionActionKind::InlineAndRemovePrivate,
        canonical: canonical.unit.clone(),
        duplicate: duplicate.unit.clone(),
        summary: format!(
            "Inline {}/{}::{} -> {} ({} call site(s)) and remove it",
            duplicate.unit.repo,
            duplicate.unit.path,
            duplicate.unit.symbol,
            canonical.unit.symbol,
            plan.call_sites.len()
        ),
        edits,
        preview_diff,
    })
}

/// Delegate the duplicate method's body to the canonical method of the same `impl` block.
/// `dup.2` is the duplicate's signature without its receiver.
fn build_method_delegate_action(
    seq: usize,
    canon: (&CodeUnitRef, &ImplMethod<'_>),
    dup: (&CodeUnitRef, &ImplMethod<'_>, &syn::Signature),
    src: &str,
) -> Result<ExtractionAction, String> {
    let (canon_ref, canon_method) = canon;
    let (dup_ref, dup_method, dup_sig) = dup;
    let receiver_args: &[&str] = if canon_method.method.sig.receiver().is_some() {
        &["self"]
    } else {
        &[]
    };
    let call = build_delegation_call(
        &method_call_target(canon_method.method),
        dup_sig,
        receiver_args,
        &[],
    )?;
    let edits = delegate_fn_edits(
        dup_ref,
        src,
        &dup_method.method.sig,
        &dup_method.method.block,
        &call,
        format!("Delegate `{}` to `{}`", dup_ref.symbol, canon_ref.symbol),
    )?;
    let preview_diff = checked_preview(&dup_ref.path, src, &edits)?;
    Ok(ExtractionAction {
        id: format!("extract-{seq}"),
        kind: ExtractionActionKind::SameImplMethodDelegate,
        canonical: canon_ref.clone(),
        duplicate: dup_ref.clone(),
        summary: format!(
            "Delegate method {}/{}::{} -> {}",
            dup_ref.repo, dup_ref.path, dup_ref.symbol, canon_ref.symbol
        ),
        edits,
        preview_diff,
    })
}

pub(super) fn split_crate_src_prefix(rel_path: &str) -> Option<(&str, &str)> {
    if let Some(rest) = rel_path.strip_prefix("src/") {
        return Some(("", rest));
    }
    let idx = rel_path.find("/src/")?;
    Some((&rel_path[..=idx], &rel_path[idx + 5..]))
}

pub(super) fn resolve_extract_target(crate_prefix: &str, extract_to: &str) -> String {
    let cleaned = extract_to.trim_start_matches("./").replace('\\', "/");
    if cleaned.starts_with(crate_prefix) {
        cleaned
    } else if cleaned.starts_with("src/") {
        format!("{crate_prefix}{cleaned}")
    } else {
        format!("{crate_prefix}src/{cleaned}")
    }
}

pub(super) fn module_path_from_crate_file(
    crate_prefix: &str,
    target_path: &str,
) -> Option<Vec<String>> {
    let expected_src = format!("{crate_prefix}src/");
    let rel = target_path.strip_prefix(&expected_src)?;
    let no_ext = rel.strip_suffix(".rs")?;
    let mut parts: Vec<String> = no_ext
        .split('/')
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    if parts.last().map(String::as_str) == Some("mod") {
        parts.pop();
    }
    if parts.is_empty()
        || parts.iter().any(|p| {
            p == "lib" || p == "main" || !p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    {
        return None;
    }
    Some(parts)
}

pub(super) fn find_crate_root_file<'a>(
    repo: &str,
    crate_prefix: &str,
    sources: &'a BTreeMap<SourceKey, String>,
) -> Option<(String, &'a str)> {
    ["src/lib.rs", "src/main.rs"]
        .into_iter()
        .find_map(|candidate| {
            let path = format!("{crate_prefix}{candidate}");
            sources
                .get(&(repo.to_owned(), path.clone()))
                .map(|src| (path, src.as_str()))
        })
}

/// Extract `(package_name, version)` from a dependency repo identifier such as
/// `dep:cargo:serde@1.0.200`, `dep:cargo:serde@1.0.200:1a2b3c4d`, or `dep:nix:nixpkgs@abcdef12`.
pub(super) fn parse_dep_repo_id(repo: &str) -> (Option<String>, Option<String>) {
    fn strip_suffixes(s: &str) -> &str {
        let s = s.split('#').next().unwrap_or(s);
        s.split(':').next().unwrap_or(s)
    }
    if let Some(rest) = repo.strip_prefix("dep:cargo:") {
        let rest = strip_suffixes(rest);
        if let Some((pkg, ver)) = rest.split_once('@') {
            return (
                (!pkg.is_empty()).then(|| pkg.to_owned()),
                (!ver.is_empty()).then(|| ver.to_owned()),
            );
        }
        return ((!rest.is_empty()).then(|| rest.to_owned()), None);
    }
    if let Some(rest) = repo.strip_prefix("dep:nix:") {
        let rest = strip_suffixes(rest);
        if let Some((pkg, rev)) = rest.split_once('@') {
            return (
                (!pkg.is_empty()).then(|| pkg.to_owned()),
                (!rev.is_empty()).then(|| rev.to_owned()),
            );
        }
        return ((!rest.is_empty()).then(|| rest.to_owned()), None);
    }
    (None, None)
}

// ---------------------------------------------------------------------------
// Intra-file & intra-impl call graphs for delegation-cycle prevention
// ---------------------------------------------------------------------------

/// Unique `(line, column)` key for an `impl` block within its file.
fn impl_span_key(imp: &syn::ItemImpl) -> (usize, usize) {
    let lc = imp.impl_token.span.start();
    (lc.line, lc.column)
}

fn is_crate_root_path(rel_path: &str) -> bool {
    rel_path == "src/lib.rs"
        || rel_path == "src/main.rs"
        || rel_path.ends_with("/src/lib.rs")
        || rel_path.ends_with("/src/main.rs")
}

/// Build the pure intra-file call graph over every module-level `Item::Fn` in `file`.
fn build_file_call_graph(rel_path: &str, file: &syn::File) -> CallGraph {
    let mut entries: Vec<(Vec<String>, &syn::ItemFn)> = Vec::new();
    let mut known_fns: BTreeSet<String> = BTreeSet::new();
    walk_modules(&file.items, &mut Vec::new(), &mut |item, module| {
        if let syn::Item::Fn(func) = item {
            let sym = qualify(module, &func.sig.ident.to_string());
            known_fns.insert(sym);
            entries.push((module.to_vec(), func));
        }
    });
    let is_crate_root = is_crate_root_path(rel_path);
    let file_mod_prefix = split_crate_src_prefix(rel_path)
        .and_then(|(prefix, _)| module_path_from_crate_file(prefix, rel_path));

    let mut graph = CallGraph::new();
    for (module, func) in entries {
        let caller = qualify(&module, &func.sig.ident.to_string());
        let mut collector = FnCallCollector {
            module: &module,
            known_fns: &known_fns,
            is_crate_root,
            file_mod_prefix: file_mod_prefix.as_deref(),
            scopes: Vec::new(),
            callees: BTreeSet::new(),
        };
        collector.visit_fn_body(func);
        graph.entry(caller).or_default().extend(collector.callees);
    }
    graph
}

struct FnCallCollector<'a> {
    module: &'a [String],
    known_fns: &'a BTreeSet<String>,
    is_crate_root: bool,
    file_mod_prefix: Option<&'a [String]>,
    scopes: Vec<BTreeSet<String>>,
    callees: BTreeSet<String>,
}

impl FnCallCollector<'_> {
    fn push_scope(&mut self) {
        self.scopes.push(BTreeSet::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind_pat(&mut self, pat: &syn::Pat) {
        let mut names = Vec::new();
        pat_idents(pat, &mut names);
        if let Some(frame) = self.scopes.last_mut() {
            frame.extend(names);
        }
    }

    fn is_shadowed(&self, name: &str) -> bool {
        self.scopes.iter().rev().any(|frame| frame.contains(name))
    }

    fn visit_fn_body(&mut self, func: &syn::ItemFn) {
        self.push_scope();
        for input in &func.sig.inputs {
            if let syn::FnArg::Typed(pt) = input {
                self.bind_pat(&pt.pat);
            }
        }
        self.visit_block(&func.block);
        self.pop_scope();
    }

    fn resolve_path(&self, path: &syn::Path) -> Option<String> {
        if path.leading_colon.is_some() || path.segments.is_empty() {
            return None;
        }
        let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        match segs.as_slice() {
            [single] => (!self.is_shadowed(single)).then(|| qualify(self.module, single)),
            [head, rest @ ..] if head == "self" && !rest.is_empty() => {
                Some(qualify(self.module, &rest.join("::")))
            }
            [head, ..] if head == "super" => {
                let supers = segs.iter().take_while(|s| s.as_str() == "super").count();
                if supers <= self.module.len() && supers < segs.len() {
                    let prefix = &self.module[..self.module.len() - supers];
                    Some(qualify(prefix, &segs[supers..].join("::")))
                } else {
                    None
                }
            }
            [head, rest @ ..] if head == "crate" && !rest.is_empty() => {
                if self.is_crate_root {
                    Some(rest.join("::"))
                } else if let Some(fmod) = self.file_mod_prefix
                    && rest.len() > fmod.len()
                    && rest[..fmod.len()] == fmod[..]
                {
                    Some(rest[fmod.len()..].join("::"))
                } else {
                    None
                }
            }
            _ => Some(qualify(self.module, &segs.join("::"))),
        }
    }

    fn visit_parsed_macro(&mut self, body: &ParsedMacroBody) {
        match body {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for expr in exprs {
                    self.visit_expr(expr);
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.push_scope();
                self.bind_pat(pat);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
                self.pop_scope();
            }
            ParsedMacroBody::FormatCall { args, .. } => {
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(expr)
                        | FormatMacroArg::Named { value: expr, .. } => {
                            self.visit_expr(expr);
                        }
                    }
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for FnCallCollector<'_> {
    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.push_scope();
        syn::visit::visit_block(self, node);
        self.pop_scope();
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.bind_pat(&node.pat);
    }

    fn visit_item(&mut self, node: &'ast syn::Item) {
        if let syn::Item::Fn(nested) = node {
            self.visit_fn_body(nested);
        }
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.push_scope();
        for input in &node.inputs {
            self.bind_pat(input);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.push_scope();
        self.bind_pat(&node.pat);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        self.push_scope();
        self.bind_pat(&node.pat);
        if let Some((_, guard)) = &node.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.then_branch);
        self.pop_scope();
        if let Some((_, else_branch)) = &node.else_branch {
            self.visit_expr(else_branch);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        self.visit_expr(&node.expr);
        self.bind_pat(&node.pat);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if node.qself.is_none()
            && let Some(target) = self.resolve_path(&node.path)
            && self.known_fns.contains(&target)
        {
            self.callees.insert(target);
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if let Some(Ok(body)) = parse_known_macro(node) {
            self.visit_parsed_macro(&body);
        }
    }
}

/// Whether `ty` is `Self`, `<self_ty_name>`, or a reference to either.
fn is_self_like_type(ty: &syn::Type, self_ty_name: Option<&str>) -> bool {
    match ty {
        syn::Type::Paren(p) => is_self_like_type(&p.elem, self_ty_name),
        syn::Type::Group(g) => is_self_like_type(&g.elem, self_ty_name),
        syn::Type::Reference(r) => is_self_like_type(&r.elem, self_ty_name),
        syn::Type::Path(tp) if tp.qself.is_none() && tp.path.leading_colon.is_none() => {
            tp.path.get_ident().is_some_and(|id| {
                let s = id.to_string();
                s == "Self" || self_ty_name == Some(s.as_str())
            })
        }
        _ => false,
    }
}

/// Bare identifier at the core of a method-call receiver (peeling parens, refs, and derefs).
fn receiver_root_ident(expr: &syn::Expr) -> Option<String> {
    let mut cur = strip_parens_expr(expr);
    loop {
        match cur {
            syn::Expr::Reference(r) => cur = strip_parens_expr(&r.expr),
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => {
                cur = strip_parens_expr(&u.expr);
            }
            syn::Expr::Path(ep)
                if ep.qself.is_none()
                    && ep.path.leading_colon.is_none()
                    && ep.path.segments.len() == 1
                    && ep.path.segments[0].arguments.is_none() =>
            {
                return Some(ep.path.segments[0].ident.to_string());
            }
            _ => return None,
        }
    }
}

/// Build the pure intra-`impl` method call graph for one inherent `impl` block.
fn build_impl_call_graph(imp: &syn::ItemImpl) -> CallGraph {
    let impl_methods: BTreeSet<String> = imp
        .items
        .iter()
        .filter_map(|item| match item {
            syn::ImplItem::Fn(m) => Some(m.sig.ident.to_string()),
            _ => None,
        })
        .collect();
    let self_ty_name = plain_self_ty(imp);
    let mut graph = CallGraph::new();
    for item in &imp.items {
        let syn::ImplItem::Fn(method) = item else {
            continue;
        };
        let caller = method.sig.ident.to_string();
        let mut collector = ImplCallCollector {
            impl_methods: &impl_methods,
            self_ty_name: self_ty_name.as_deref(),
            scopes: Vec::new(),
            callees: BTreeSet::new(),
        };
        collector.push_scope();
        for input in &method.sig.inputs {
            match input {
                syn::FnArg::Receiver(_) => collector.bind_name("self".to_owned(), true),
                syn::FnArg::Typed(pt) => {
                    let is_self = is_self_like_type(&pt.ty, self_ty_name.as_deref());
                    if let syn::Pat::Ident(pi) = pt.pat.as_ref()
                        && pi.by_ref.is_none()
                        && pi.subpat.is_none()
                    {
                        collector.bind_name(pi.ident.to_string(), is_self);
                    } else {
                        collector.shadow_pat(&pt.pat);
                    }
                }
            }
        }
        collector.visit_block(&method.block);
        collector.pop_scope();
        graph.entry(caller).or_default().extend(collector.callees);
    }
    graph
}

struct ImplCallCollector<'a> {
    impl_methods: &'a BTreeSet<String>,
    self_ty_name: Option<&'a str>,
    scopes: Vec<BTreeMap<String, bool>>,
    callees: BTreeSet<String>,
}

impl ImplCallCollector<'_> {
    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind_name(&mut self, name: String, is_self: bool) {
        if let Some(frame) = self.scopes.last_mut() {
            frame.insert(name, is_self);
        }
    }

    fn shadow_pat(&mut self, pat: &syn::Pat) {
        let mut names = Vec::new();
        pat_idents(pat, &mut names);
        for name in names {
            self.bind_name(name, false);
        }
    }

    fn is_self_binding(&self, name: &str) -> bool {
        for frame in self.scopes.iter().rev() {
            if let Some(&flag) = frame.get(name) {
                return flag;
            }
        }
        false
    }

    fn visit_parsed_macro(&mut self, body: &ParsedMacroBody) {
        match body {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for expr in exprs {
                    self.visit_expr(expr);
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.push_scope();
                self.shadow_pat(pat);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
                self.pop_scope();
            }
            ParsedMacroBody::FormatCall { args, .. } => {
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(expr)
                        | FormatMacroArg::Named { value: expr, .. } => {
                            self.visit_expr(expr);
                        }
                    }
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for ImplCallCollector<'_> {
    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.push_scope();
        syn::visit::visit_block(self, node);
        self.pop_scope();
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.shadow_pat(&node.pat);
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.push_scope();
        for input in &node.inputs {
            self.shadow_pat(input);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.push_scope();
        self.shadow_pat(&node.pat);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        self.push_scope();
        self.shadow_pat(&node.pat);
        if let Some((_, guard)) = &node.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.then_branch);
        self.pop_scope();
        if let Some((_, else_branch)) = &node.else_branch {
            self.visit_expr(else_branch);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        self.visit_expr(&node.expr);
        self.shadow_pat(&node.pat);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        let method = node.method.to_string();
        if self.impl_methods.contains(&method)
            && receiver_root_ident(&node.receiver).is_some_and(|id| self.is_self_binding(&id))
        {
            self.callees.insert(method);
        }
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if node.qself.is_none()
            && node.path.leading_colon.is_none()
            && node.path.segments.len() == 2
        {
            let head = node.path.segments[0].ident.to_string();
            let tail = node.path.segments[1].ident.to_string();
            if (head == "Self" || self.self_ty_name == Some(head.as_str()))
                && self.impl_methods.contains(&tail)
            {
                self.callees.insert(tail);
            }
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if let Some(Ok(body)) = parse_known_macro(node) {
            self.visit_parsed_macro(&body);
        }
    }
}

// ---------------------------------------------------------------------------
// Conservative indirect-call & address-taken AST guards (VeinRatchetAndCalls)
// ---------------------------------------------------------------------------

/// Whether `seg` looks like a module path segment rather than a capitalized type/enum name.
fn is_module_like_segment(seg: &str) -> bool {
    matches!(seg, "self" | "super" | "crate")
        || seg
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_lowercase() || c == '_')
}

/// Conservatively scan an unparsed custom macro token stream for `target_ident` appearing
/// outside an immediate direct-call position (`target_ident(...)`).
fn tokens_take_fn_address(tokens: proc_macro2::TokenStream, target_ident: &str) -> bool {
    let mut iter = tokens.into_iter().peekable();
    while let Some(tt) = iter.next() {
        match tt {
            proc_macro2::TokenTree::Ident(id) if id == target_ident => {
                let followed_by_call_parens = matches!(
                    iter.peek(),
                    Some(proc_macro2::TokenTree::Group(g))
                        if g.delimiter() == proc_macro2::Delimiter::Parenthesis
                );
                if !followed_by_call_parens {
                    return true;
                }
            }
            proc_macro2::TokenTree::Group(g)
                if tokens_take_fn_address(g.stream(), target_ident) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Detect whether `fn_name` (either a bare function name like `"dup"` or a module-qualified
/// symbol like `"inner::dup"`) appears as a value expression anywhere in `file` outside direct
/// call-callee position (`Expr::Call { func }` where `func` is a direct path to `fn_name`),
/// e.g. `let fp = dup;`, `apply(dup)`, `[dup]`, `Some(dup)`, `vec![dup]`, `S { cb: dup }`.
pub(crate) fn is_fn_address_taken(file: &syn::File, fn_name: &str) -> bool {
    let target_segments: Vec<&str> = fn_name.split("::").filter(|s| !s.is_empty()).collect();
    let Some(&target_ident) = target_segments.last() else {
        return false;
    };
    let mut visitor = AddressTakenVisitor {
        fn_name,
        target_ident,
        target_segments,
        module: Vec::new(),
        scopes: Vec::new(),
        found: false,
    };
    for item in &file.items {
        visitor.visit_item(item);
        if visitor.found {
            break;
        }
    }
    visitor.found
}

struct AddressTakenVisitor<'a> {
    fn_name: &'a str,
    target_ident: &'a str,
    target_segments: Vec<&'a str>,
    module: Vec<String>,
    scopes: Vec<BTreeSet<String>>,
    found: bool,
}

impl AddressTakenVisitor<'_> {
    fn push_scope(&mut self) {
        self.scopes.push(BTreeSet::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind_pat(&mut self, pat: &syn::Pat) {
        let mut names = Vec::new();
        pat_idents(pat, &mut names);
        if let Some(frame) = self.scopes.last_mut() {
            frame.extend(names);
        }
    }

    fn is_shadowed(&self, name: &str) -> bool {
        self.scopes.iter().rev().any(|frame| frame.contains(name))
    }

    fn target_module_prefix(&self) -> &[&str] {
        &self.target_segments[..self.target_segments.len().saturating_sub(1)]
    }

    fn module_can_name_target_bare(&self) -> bool {
        let prefix = self.target_module_prefix();
        if prefix.is_empty() {
            return true;
        }
        self.module.len() >= prefix.len()
            && self.module[..prefix.len()]
                .iter()
                .zip(prefix.iter())
                .all(|(a, b)| a.as_str() == *b)
    }

    fn path_matches_target(&self, path: &syn::Path) -> bool {
        if path.segments.is_empty() {
            return false;
        }
        let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        let Some(last) = segs.last() else {
            return false;
        };
        if last.as_str() != self.target_ident {
            return false;
        }
        if segs.len() == 1 {
            return path.leading_colon.is_none()
                && !self.is_shadowed(self.target_ident)
                && self.module_can_name_target_bare();
        }
        if !segs[..segs.len() - 1]
            .iter()
            .all(|s| is_module_like_segment(s))
        {
            return false;
        }
        if self.target_segments.len() == 1 {
            return true;
        }
        let resolved = match segs.as_slice() {
            [head, rest @ ..] if head == "self" && !rest.is_empty() => {
                Some(qualify(&self.module, &rest.join("::")))
            }
            [head, ..] if head == "super" => {
                let supers = segs.iter().take_while(|s| s.as_str() == "super").count();
                if supers <= self.module.len() && supers < segs.len() {
                    let prefix = &self.module[..self.module.len() - supers];
                    Some(qualify(prefix, &segs[supers..].join("::")))
                } else {
                    None
                }
            }
            [head, rest @ ..] if head == "crate" && !rest.is_empty() => Some(rest.join("::")),
            _ => Some(qualify(&self.module, &segs.join("::"))),
        };
        if resolved.as_deref() == Some(self.fn_name) {
            return true;
        }
        segs.len() >= self.target_segments.len()
            && segs[segs.len() - self.target_segments.len()..]
                .iter()
                .zip(self.target_segments.iter())
                .all(|(a, b)| a.as_str() == *b)
    }

    fn visit_fn_inputs_and_block(&mut self, sig: &syn::Signature, block: &syn::Block) {
        self.push_scope();
        for input in &sig.inputs {
            if let syn::FnArg::Typed(pt) = input {
                self.bind_pat(&pt.pat);
            }
        }
        self.visit_block(block);
        self.pop_scope();
    }

    fn visit_parsed_macro(&mut self, body: &ParsedMacroBody) {
        match body {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for expr in exprs {
                    self.visit_expr(expr);
                    if self.found {
                        return;
                    }
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.push_scope();
                self.bind_pat(pat);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
                self.pop_scope();
            }
            ParsedMacroBody::FormatCall { args, .. } => {
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(expr)
                        | FormatMacroArg::Named { value: expr, .. } => {
                            self.visit_expr(expr);
                            if self.found {
                                return;
                            }
                        }
                    }
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for AddressTakenVisitor<'_> {
    fn visit_item(&mut self, node: &'ast syn::Item) {
        if self.found {
            return;
        }
        match node {
            syn::Item::Fn(func) => {
                self.visit_fn_inputs_and_block(&func.sig, &func.block);
            }
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    self.module.push(m.ident.to_string());
                    for item in items {
                        self.visit_item(item);
                        if self.found {
                            break;
                        }
                    }
                    self.module.pop();
                }
            }
            syn::Item::Impl(imp) => {
                for item in &imp.items {
                    match item {
                        syn::ImplItem::Fn(method) => {
                            self.visit_fn_inputs_and_block(&method.sig, &method.block);
                        }
                        syn::ImplItem::Const(c) => self.visit_expr(&c.expr),
                        syn::ImplItem::Macro(m) => self.visit_macro(&m.mac),
                        _ => {}
                    }
                    if self.found {
                        break;
                    }
                }
            }
            syn::Item::Trait(tr) => {
                for item in &tr.items {
                    match item {
                        syn::TraitItem::Fn(method) => {
                            if let Some(block) = &method.default {
                                self.visit_fn_inputs_and_block(&method.sig, block);
                            }
                        }
                        syn::TraitItem::Const(c) => {
                            if let Some((_, expr)) = &c.default {
                                self.visit_expr(expr);
                            }
                        }
                        syn::TraitItem::Macro(m) => self.visit_macro(&m.mac),
                        _ => {}
                    }
                    if self.found {
                        break;
                    }
                }
            }
            syn::Item::Const(c) => self.visit_expr(&c.expr),
            syn::Item::Static(s) => self.visit_expr(&s.expr),
            syn::Item::Macro(m) => self.visit_macro(&m.mac),
            _ => {}
        }
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        if self.found {
            return;
        }
        self.push_scope();
        syn::visit::visit_block(self, node);
        self.pop_scope();
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if self.found {
            return;
        }
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.bind_pat(&node.pat);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        if self.found {
            return;
        }
        self.push_scope();
        for input in &node.inputs {
            self.bind_pat(input);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        if self.found {
            return;
        }
        self.visit_expr(&node.expr);
        self.push_scope();
        self.bind_pat(&node.pat);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        if self.found {
            return;
        }
        self.push_scope();
        self.bind_pat(&node.pat);
        if let Some((_, guard)) = &node.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        if self.found {
            return;
        }
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.then_branch);
        self.pop_scope();
        if let Some((_, else_branch)) = &node.else_branch {
            self.visit_expr(else_branch);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        if self.found {
            return;
        }
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        if self.found {
            return;
        }
        self.visit_expr(&node.expr);
        self.bind_pat(&node.pat);
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if self.found {
            return;
        }
        let callee = strip_parens_expr(&node.func);
        let is_direct_target_call = matches!(
            callee,
            syn::Expr::Path(ep) if ep.qself.is_none() && self.path_matches_target(&ep.path)
        );
        if !is_direct_target_call {
            self.visit_expr(&node.func);
        }
        for arg in &node.args {
            if self.found {
                return;
            }
            self.visit_expr(arg);
        }
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if self.found {
            return;
        }
        if node.qself.is_none() && self.path_matches_target(&node.path) {
            self.found = true;
        }
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if self.found {
            return;
        }
        match parse_known_macro(node) {
            Some(Ok(body)) => self.visit_parsed_macro(&body),
            Some(Err(_)) | None => {
                if tokens_take_fn_address(node.tokens.clone(), self.target_ident) {
                    self.found = true;
                }
            }
        }
    }
}

/// Detect whether `item_fn`'s body contains an indirect call — a call whose callee is a
/// non-path expression (field `(s.cb)(x)`, index `table[i](x)`, deref `(*fp)(x)`, closure,
/// call result, etc.), a local variable / parameter / closure binding (`f(x)`), or an
/// invocation of a non-allowlisted macro.
pub(crate) fn fn_contains_indirect_call(item_fn: &syn::ItemFn) -> bool {
    let empty = BTreeSet::new();
    fn_contains_indirect_call_with_statics(item_fn, &empty)
}

fn fn_contains_indirect_call_with_statics(
    item_fn: &syn::ItemFn,
    const_or_static_names: &BTreeSet<String>,
) -> bool {
    let mut visitor = IndirectCallVisitor {
        const_or_static_names,
        scopes: Vec::new(),
        found: false,
    };
    visitor.visit_fn_body(item_fn);
    visitor.found
}

/// Collect the set of module-level functions in `file` whose bodies contain an indirect call
/// (including calls to module-level `const`/`static` function-pointer items).
fn build_file_indirect_calls(file: &syn::File) -> BTreeSet<String> {
    let mut const_or_static_names = BTreeSet::new();
    let mut entries: Vec<(Vec<String>, &syn::ItemFn)> = Vec::new();
    walk_modules(
        &file.items,
        &mut Vec::new(),
        &mut |item, module| match item {
            syn::Item::Fn(func) => entries.push((module.to_vec(), func)),
            syn::Item::Const(c) => {
                const_or_static_names.insert(c.ident.to_string());
            }
            syn::Item::Static(s) => {
                const_or_static_names.insert(s.ident.to_string());
            }
            _ => {}
        },
    );
    let mut out = BTreeSet::new();
    for (module, func) in entries {
        if fn_contains_indirect_call(func)
            || (!const_or_static_names.is_empty()
                && fn_contains_indirect_call_with_statics(func, &const_or_static_names))
        {
            out.insert(qualify(&module, &func.sig.ident.to_string()));
        }
    }
    out
}

struct IndirectCallVisitor<'a> {
    const_or_static_names: &'a BTreeSet<String>,
    scopes: Vec<BTreeSet<String>>,
    found: bool,
}

impl IndirectCallVisitor<'_> {
    fn push_scope(&mut self) {
        self.scopes.push(BTreeSet::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind_pat(&mut self, pat: &syn::Pat) {
        let mut names = Vec::new();
        pat_idents(pat, &mut names);
        if let Some(frame) = self.scopes.last_mut() {
            frame.extend(names);
        }
    }

    fn bind_name(&mut self, name: String) {
        if let Some(frame) = self.scopes.last_mut() {
            frame.insert(name);
        }
    }

    fn is_local_binding(&self, name: &str) -> bool {
        self.scopes.iter().rev().any(|frame| frame.contains(name))
    }

    fn visit_fn_body(&mut self, func: &syn::ItemFn) {
        self.push_scope();
        for input in &func.sig.inputs {
            if let syn::FnArg::Typed(pt) = input {
                self.bind_pat(&pt.pat);
            }
        }
        self.visit_block(&func.block);
        self.pop_scope();
    }

    fn visit_parsed_macro(&mut self, body: &ParsedMacroBody) {
        match body {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for expr in exprs {
                    self.visit_expr(expr);
                    if self.found {
                        return;
                    }
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.push_scope();
                self.bind_pat(pat);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
                self.pop_scope();
            }
            ParsedMacroBody::FormatCall { args, .. } => {
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(expr)
                        | FormatMacroArg::Named { value: expr, .. } => {
                            self.visit_expr(expr);
                            if self.found {
                                return;
                            }
                        }
                    }
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for IndirectCallVisitor<'_> {
    fn visit_block(&mut self, node: &'ast syn::Block) {
        if self.found {
            return;
        }
        self.push_scope();
        syn::visit::visit_block(self, node);
        self.pop_scope();
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if self.found {
            return;
        }
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.bind_pat(&node.pat);
    }

    fn visit_item(&mut self, node: &'ast syn::Item) {
        if self.found {
            return;
        }
        match node {
            syn::Item::Fn(nested) => self.visit_fn_body(nested),
            syn::Item::Const(c) => {
                self.visit_expr(&c.expr);
                self.bind_name(c.ident.to_string());
            }
            syn::Item::Static(s) => {
                self.visit_expr(&s.expr);
                self.bind_name(s.ident.to_string());
            }
            syn::Item::Macro(m) => self.visit_macro(&m.mac),
            _ => {}
        }
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        if self.found {
            return;
        }
        self.push_scope();
        for input in &node.inputs {
            self.bind_pat(input);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        if self.found {
            return;
        }
        self.visit_expr(&node.expr);
        self.push_scope();
        self.bind_pat(&node.pat);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        if self.found {
            return;
        }
        self.push_scope();
        self.bind_pat(&node.pat);
        if let Some((_, guard)) = &node.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&node.body);
        self.pop_scope();
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        if self.found {
            return;
        }
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.then_branch);
        self.pop_scope();
        if let Some((_, else_branch)) = &node.else_branch {
            self.visit_expr(else_branch);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        if self.found {
            return;
        }
        self.push_scope();
        self.visit_expr(&node.cond);
        self.visit_block(&node.body);
        self.pop_scope();
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        if self.found {
            return;
        }
        self.visit_expr(&node.expr);
        self.bind_pat(&node.pat);
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if self.found {
            return;
        }
        let callee = strip_parens_expr(&node.func);
        match callee {
            syn::Expr::Path(ep) => {
                if ep.qself.is_none()
                    && ep.path.leading_colon.is_none()
                    && ep.path.segments.len() == 1
                {
                    let name = ep.path.segments[0].ident.to_string();
                    if self.is_local_binding(&name) || self.const_or_static_names.contains(&name) {
                        self.found = true;
                        return;
                    }
                } else if ep.qself.is_none()
                    && let Some(last) = ep.path.segments.last()
                    && self.const_or_static_names.contains(&last.ident.to_string())
                {
                    self.found = true;
                    return;
                }
            }
            _ => {
                self.found = true;
                return;
            }
        }
        syn::visit::visit_expr_call(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if self.found {
            return;
        }
        match parse_known_macro(node) {
            Some(Ok(body)) => self.visit_parsed_macro(&body),
            Some(Err(_)) | None => {
                self.found = true;
            }
        }
    }
}

#[cfg(test)]
mod acyclicity_tests {
    use super::*;
    use crate::Analyzer;
    use crate::extract::{AutoParameterize, MethodExtraction, apply_file_edits};
    use crate::index::{AnalysisConfig, CrossRepoPolicy};

    fn analyze_and_plan_small(
        files: &[(&str, &str)],
        config: ExtractConfig,
    ) -> (ExtractionPlan, BTreeMap<SourceKey, String>) {
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 10,
            min_shared_shingles: 2,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..AnalysisConfig::default()
        });
        let mut sources = BTreeMap::new();
        for (path, src) in files {
            analyzer.ingest_source("demo", path, src);
            sources.insert(("demo".to_owned(), (*path).to_owned()), (*src).to_owned());
        }
        let report = analyzer.finish();
        let plan = plan_extractions(&report, &sources, &config);
        (plan, sources)
    }

    #[test]
    fn same_file_call_graph_flips_direction_when_canon_reaches_dup() {
        let src = r#"pub fn alpha(x: u32) -> u32 {
    if x == 0 {
        return 1;
    }
    let y = x.wrapping_mul(3).wrapping_add(1);
    self::beta(x - 1).wrapping_add(y)
}

pub fn beta(n: u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let z = n.wrapping_mul(3).wrapping_add(1);
    self::beta(n - 1).wrapping_add(z)
}
"#;
        let (plan, sources) =
            analyze_and_plan_small(&[("src/lib.rs", src)], ExtractConfig::default());
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions[0].canonical.symbol, "beta");
        assert_eq!(plan.actions[0].duplicate.symbol, "alpha");
        let edits: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("demo".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &edits,
        )
        .unwrap();
        assert!(
            rewritten.contains("pub fn alpha(x: u32) -> u32 {\n    self::beta(x)\n}"),
            "{rewritten}"
        );
        assert!(!rewritten.contains("self::alpha"), "{rewritten}");
    }

    #[test]
    fn same_file_mutual_reachability_fails_closed_to_manual_plan() {
        let src = r#"pub fn alpha(x: u32) -> u32 {
    let mut acc = x.wrapping_mul(5);
    for i in 0..4u32 {
        acc = acc.wrapping_add(i);
    }
    dispatch(acc)
}

pub fn beta(y: u32) -> u32 {
    let mut total = y.wrapping_mul(5);
    for j in 0..4u32 {
        total = total.wrapping_add(j);
    }
    dispatch(total)
}

fn dispatch(v: u32) -> u32 {
    if v > 100 {
        alpha(v - 100) + beta(v - 100)
    } else {
        v
    }
}
"#;
        let (plan, _) = analyze_and_plan_small(&[("src/lib.rs", src)], ExtractConfig::default());
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            plan.manual_plans.iter().any(|p| matches!(
                &p.reason,
                ManualPlanReason::NotAutoExtractable { detail }
                    if detail.contains("mutual-recursion") && detail.contains("cycle")
            )),
            "{:#?}",
            plan.manual_plans
        );
    }

    #[test]
    fn same_impl_method_call_graph_prevents_mutual_recursion() {
        let src = r#"pub struct Runner {
    seed: u32,
}

impl Runner {
    pub fn step_a(&self, x: u32) -> u32 {
        if x == 0 {
            return self.seed;
        }
        let y = x.wrapping_mul(3).wrapping_add(self.seed);
        self.relay(x - 1).wrapping_add(y)
    }

    pub fn step_b(&self, n: u32) -> u32 {
        if n == 0 {
            return self.seed;
        }
        let z = n.wrapping_mul(3).wrapping_add(self.seed);
        self.relay(n - 1).wrapping_add(z)
    }

    fn relay(&self, v: u32) -> u32 {
        if v == 0 {
            self.seed
        } else {
            self.step_b(v - 1)
        }
    }
}
"#;
        let cfg = ExtractConfig {
            method_extraction: MethodExtraction::SameImplDelegate,
            ..ExtractConfig::default()
        };
        let (plan, sources) = analyze_and_plan_small(&[("src/lib.rs", src)], cfg);
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        assert!(plan.actions[0].canonical.symbol.ends_with("step_b"));
        assert!(plan.actions[0].duplicate.symbol.ends_with("step_a"));
        let edits: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("demo".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &edits,
        )
        .unwrap();
        assert!(rewritten.contains("Self::step_b(self, x)"), "{rewritten}");
        assert!(!rewritten.contains("Self::step_a"), "{rewritten}");

        // When `relay` reaches both `step_a` and `step_b`, neither direction is acyclic:
        // must fail closed to a manual plan mentioning mutual recursion / cycle.
        let mutual = src.replace(
            "self.step_b(v - 1)",
            "self.step_a(v - 1).wrapping_add(self.step_b(v - 1))",
        );
        let cfg = ExtractConfig {
            method_extraction: MethodExtraction::SameImplDelegate,
            ..ExtractConfig::default()
        };
        let (plan, _) = analyze_and_plan_small(&[("src/lib.rs", &mutual)], cfg);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            plan.manual_plans.iter().any(|p| matches!(
                &p.reason,
                ManualPlanReason::NotAutoExtractable { detail }
                    if detail.contains("mutual-recursion") && detail.contains("cycle")
            )),
            "{:#?}",
            plan.manual_plans
        );
    }

    #[test]
    fn thin_delegation_wrappers_are_never_re_extracted_into_wrappers_of_wrappers() {
        let lib = "pub mod a;\npub mod b;\npub mod vein_shared;\n";
        let shared = "pub(crate) fn compute(x: u32, y: u32, z: u32, k: u32) -> u32 {\n    x.wrapping_mul(k).wrapping_add(y ^ z)\n}\n";
        let a = "pub fn compute_a(x: u32, y: u32, z: u32) -> u32 {\n    crate::vein_shared::compute(x, y, z, 10u32)\n}\n";
        let b = "pub fn compute_b(x: u32, y: u32, z: u32) -> u32 {\n    crate::vein_shared::compute(x, y, z, 20u32)\n}\n";
        let cfg = ExtractConfig {
            extract_to: Some("src/vein_shared.rs".to_owned()),
            auto_parameterize: AutoParameterize::Enabled { max_params: 3 },
            ..ExtractConfig::default()
        };
        let (plan, _) = analyze_and_plan_small(
            &[
                ("src/lib.rs", lib),
                ("src/a.rs", a),
                ("src/b.rs", b),
                ("src/vein_shared.rs", shared),
            ],
            cfg,
        );
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
    }

    #[test]
    fn address_taken_helper_distinguishes_value_use_from_direct_calls() {
        let direct_only = syn::parse_file(
            r#"
            pub fn dup(x: u32) -> u32 { x + 1 }
            pub fn caller(x: u32) -> u32 { dup(x) + self::dup(x) }
            pub fn shadowed(dup: u32) -> u32 { dup + 1 }
            #[cfg(test)]
            mod tests {
                use super::*;
                fn t() { assert_eq!(dup(5), 6); }
            }
            "#,
        )
        .unwrap();
        assert!(!is_fn_address_taken(&direct_only, "dup"));

        for snippet in [
            "pub fn dup(x: u32) -> u32 { x } fn f() { let fp = dup; let _ = fp; }",
            "pub fn dup(x: u32) -> u32 { x } fn f() { let _ = apply(dup); }",
            "pub fn dup(x: u32) -> u32 { x } fn f() { let _ = [dup]; }",
            "pub fn dup(x: u32) -> u32 { x } fn f() { let _ = Some(dup); }",
            "pub fn dup(x: u32) -> u32 { x } fn f() { let _ = vec![dup]; }",
            "pub fn dup(x: u32) -> u32 { x } static FP: fn(u32) -> u32 = self::dup;",
        ] {
            let parsed = syn::parse_file(snippet).unwrap();
            assert!(
                is_fn_address_taken(&parsed, "dup"),
                "expected address-taken in: {snippet}"
            );
        }
    }

    #[test]
    fn indirect_call_helper_detects_fn_pointers_fields_closures_and_unknown_macros() {
        let direct_fn: syn::ItemFn = syn::parse_str(
            r#"pub fn pure_direct(x: u32) -> u32 {
                let y = helper(x).wrapping_add(1);
                let v = vec![y, self::other(y)];
                v[0]
            }"#,
        )
        .unwrap();
        assert!(!fn_contains_indirect_call(&direct_fn));

        for fn_src in [
            "pub fn a(x: u32, cb: fn(u32) -> u32) -> u32 { cb(x) }",
            "pub fn b(x: u32) -> u32 { let f = |n: u32| n + 1; f(x) }",
            "pub fn c(s: &Holder, x: u32) -> u32 { (s.cb)(x) }",
            "pub fn d(t: &[fn(u32) -> u32], x: u32) -> u32 { t[0](x) }",
            "pub fn e(x: u32) -> u32 { custom_dispatch!(x) }",
        ] {
            let item: syn::ItemFn = syn::parse_str(fn_src).unwrap();
            assert!(
                fn_contains_indirect_call(&item),
                "expected indirect call in: {fn_src}"
            );
        }
    }

    #[test]
    fn indirect_call_guard_flips_when_only_dup_is_address_taken() {
        let src = r#"pub fn alpha(x: u32, cb: fn(u32, fn(u32, u32) -> u32) -> u32) -> u32 {
    if x == 0 {
        return 1;
    }
    let y = x.wrapping_mul(3).wrapping_add(7);
    let _ = cb;
    let g: fn(u32, u32) -> u32 = combine;
    cb(x - 1, g).wrapping_add(y)
}

pub fn beta(n: u32, cb: fn(u32, fn(u32, u32) -> u32) -> u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let z = n.wrapping_mul(3).wrapping_add(7);
    let _ = cb;
    let g: fn(u32, u32) -> u32 = combine;
    cb(n - 1, g).wrapping_add(z)
}

fn combine(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

pub fn make_beta_fp() -> fn(u32, fn(u32, fn(u32, u32) -> u32) -> u32) -> u32 {
    beta
}
"#;
        let (plan, sources) =
            analyze_and_plan_small(&[("src/lib.rs", src)], ExtractConfig::default());
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions[0].canonical.symbol, "beta");
        assert_eq!(plan.actions[0].duplicate.symbol, "alpha");
        let edits: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("demo".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &edits,
        )
        .unwrap();
        assert!(rewritten.contains("self::beta(x, cb)"), "{rewritten}");
        assert!(!rewritten.contains("self::alpha"), "{rewritten}");
    }

    #[test]
    fn indirect_call_guard_fails_closed_when_both_are_address_taken() {
        let src = r#"pub fn alpha(x: u32, cb: fn(u32) -> u32) -> u32 {
    if x == 0 {
        return 1;
    }
    let y = x.wrapping_mul(5).wrapping_add(11);
    cb(x - 1).wrapping_add(y)
}

pub fn beta(n: u32, cb: fn(u32) -> u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let z = n.wrapping_mul(5).wrapping_add(11);
    cb(n - 1).wrapping_add(z)
}

pub fn table() -> [fn(u32, fn(u32) -> u32) -> u32; 2] {
    [alpha, beta]
}
"#;
        let (plan, _) = analyze_and_plan_small(&[("src/lib.rs", src)], ExtractConfig::default());
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            plan.manual_plans.iter().any(|p| matches!(
                &p.reason,
                ManualPlanReason::NotAutoExtractable { detail }
                    if detail.contains("indirect-call") && detail.contains("cycle")
            )),
            "{:#?}",
            plan.manual_plans
        );
    }

    #[test]
    fn indirect_call_guard_detects_transitive_callee_and_transitive_caller() {
        let src = r#"pub fn alpha(x: u32, cb: fn(u32) -> u32) -> u32 {
    if x == 0 {
        return 1;
    }
    let y = x.wrapping_mul(7).wrapping_add(3);
    relay(x - 1, cb).wrapping_add(y)
}

pub fn beta(n: u32, cb: fn(u32) -> u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let z = n.wrapping_mul(7).wrapping_add(3);
    relay(n - 1, cb).wrapping_add(z)
}

fn relay(v: u32, cb: fn(u32) -> u32) -> u32 {
    cb(v)
}

fn wrap_alpha(x: u32) -> u32 {
    alpha(x, identity)
}

fn wrap_beta(x: u32) -> u32 {
    beta(x, identity)
}

fn identity(v: u32) -> u32 {
    v
}

pub fn hooks() -> [fn(u32) -> u32; 2] {
    [wrap_alpha, wrap_beta]
}
"#;
        let (plan, _) = analyze_and_plan_small(&[("src/lib.rs", src)], ExtractConfig::default());
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            plan.manual_plans.iter().any(|p| matches!(
                &p.reason,
                ManualPlanReason::NotAutoExtractable { detail }
                    if detail.contains("indirect-call") && detail.contains("cycle")
            )),
            "{:#?}",
            plan.manual_plans
        );
    }

    #[test]
    fn indirect_call_guard_has_no_false_positives_without_both_conditions() {
        // Case A: address-taken dup, but NO indirect call reachable from canon -> safe!
        let direct_addr_taken = r#"pub fn alpha(x: u32) -> u32 {
    let mut acc = x.wrapping_mul(3);
    acc = acc.wrapping_add(17);
    acc ^ x.rotate_left(2)
}

pub fn beta(n: u32) -> u32 {
    let mut total = n.wrapping_mul(3);
    total = total.wrapping_add(17);
    total ^ n.rotate_left(2)
}

pub fn table() -> [fn(u32) -> u32; 2] {
    [alpha, beta]
}
"#;
        let (plan, _) = analyze_and_plan_small(
            &[("src/lib.rs", direct_addr_taken)],
            ExtractConfig::default(),
        );
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions[0].canonical.symbol, "alpha");
        assert_eq!(plan.actions[0].duplicate.symbol, "beta");

        // Case B: indirect call in canon, but NEITHER dup nor any caller is address-taken -> safe!
        let indirect_no_addr = r#"pub fn alpha(x: u32, cb: fn(u32) -> u32) -> u32 {
    if x == 0 {
        return 1;
    }
    let y = x.wrapping_mul(5).wrapping_add(11);
    cb(x - 1).wrapping_add(y)
}

pub fn beta(n: u32, cb: fn(u32) -> u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let z = n.wrapping_mul(5).wrapping_add(11);
    cb(n - 1).wrapping_add(z)
}
"#;
        let (plan, _) = analyze_and_plan_small(
            &[("src/lib.rs", indirect_no_addr)],
            ExtractConfig::default(),
        );
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions[0].canonical.symbol, "alpha");
        assert_eq!(plan.actions[0].duplicate.symbol, "beta");
    }
}
