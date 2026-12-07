//! Match triage, canonical root selection, and Tier 1 action construction.

use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;

use super::diff::render_unified_diff;
use super::edits::{
    FlattenedUseKind, TARGET_MODULE_HEADER, apply_file_edits, block_byte_span, collect_needed_uses,
    extract_fn_source_as_pub_crate, line_indent_at_offset,
};
use super::equivalence::{
    EquivalenceCheck, check_strict_alpha_equivalence, extract_simple_params, free_identifiers,
    has_impl_trait_in_inputs, uses_method_calls,
};
use super::resolve::{
    BodyNeeds, ExistingTarget, FileImportEnv, TargetModuleState, check_cross_file_resolution,
    check_target_module, file_idents,
};
use super::{
    ExtractConfig, ExtractionAction, ExtractionActionKind, ExtractionPlan, FileEdit, FileEditKind,
    ManualExtractionPlan, ManualPlanReason, SourceKey,
};
use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef, ExactMatchKind};
use crate::normalize::UnitKind;

/// Plan safe Tier 1 mechanical extractions and Tier 2 manual refactoring plans.
///
/// `sources` maps `(repo, relative_path)` to UTF-8 file contents.
pub fn plan_extractions(
    report: &AnalysisReport,
    sources: &BTreeMap<SourceKey, String>,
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

    let mut planner = Planner {
        sources,
        parsed_files: &parsed_files,
        file_envs: &file_envs,
        config,
        actions: Vec::new(),
        manual_plans: Vec::new(),
        delegated_to: BTreeMap::new(),
        target_modules: BTreeMap::new(),
    };
    for idx in earliest_site_order(report) {
        planner.plan_match(&report.matches[idx]);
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
struct Planner<'a> {
    sources: &'a BTreeMap<SourceKey, String>,
    parsed_files: &'a BTreeMap<SourceKey, syn::File>,
    file_envs: &'a BTreeMap<SourceKey, FileImportEnv>,
    config: &'a ExtractConfig,
    actions: Vec<ExtractionAction>,
    manual_plans: Vec<ManualExtractionPlan>,
    /// Units already rewritten to delegate to a canonical root, so clusters produce a
    /// clean star topology without overlapping byte spans.
    delegated_to: BTreeMap<UnitIdentity, CodeUnitRef>,
    /// Names, imports, and globs already planned into each extraction target module, to
    /// avoid duplicate definitions and conflicting or shadowing imports.
    target_modules: BTreeMap<SourceKey, TargetModuleState>,
}

/// One side of a candidate extraction: the parsed function and its file.
struct FnSite<'a> {
    unit: &'a CodeUnitRef,
    func: &'a syn::ItemFn,
    file: &'a syn::File,
    env: &'a FileImportEnv,
    src: &'a str,
}

/// Everything needed to extract a strict clone pair into a shared same-crate module.
struct SameCrateExtractCtx<'a> {
    canonical: FnSite<'a>,
    duplicate: FnSite<'a>,
    crate_prefix: &'a str,
    extract_to: &'a str,
}

impl<'a> Planner<'a> {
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
        find_top_level_fn(file, u)
    }

    fn site<'u>(&self, unit: &'u CodeUnitRef) -> Option<FnSite<'u>>
    where
        'a: 'u,
    {
        let key = (unit.repo.clone(), unit.path.clone());
        let parsed: &'a BTreeMap<SourceKey, syn::File> = self.parsed_files;
        let envs: &'a BTreeMap<SourceKey, FileImportEnv> = self.file_envs;
        let sources: &'a BTreeMap<SourceKey, String> = self.sources;
        let file = parsed.get(&key)?;
        let env = envs.get(&key)?;
        let src = sources.get(&key)?;
        let func = find_top_level_fn(file, unit)?;
        Some(FnSite {
            unit,
            func,
            file,
            env,
            src,
        })
    }

    fn plan_match(&mut self, m: &CloneMatch) {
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
                return self.manual(
                    m,
                    ManualPlanReason::MethodWithReceiver,
                    None,
                    "Extract shared method logic into a trait default method or free helper function taking shared fields.".to_owned(),
                );
            }
            UnitKind::Block => {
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
            return self.manual(
                m,
                ManualPlanReason::NearCloneDivergence,
                sig,
                format!(
                    "Near-clone (Jaccard={:.2}, Containment={:.2}): inspect diverging branches and parameterize differences before extracting a shared helper.",
                    m.jaccard, m.containment
                ),
            );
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
        let left_root = resolve_root(&m.left, &self.delegated_to);
        let right_root = resolve_root(&m.right, &self.delegated_to);
        if UnitIdentity::from_ref(&left_root) == UnitIdentity::from_ref(&right_root) {
            return;
        }

        let (canonical_ref, duplicate_ref) =
            choose_canonical_and_duplicate(&left_root, &right_root, self.parsed_files);
        if self
            .delegated_to
            .contains_key(&UnitIdentity::from_ref(&duplicate_ref))
        {
            return;
        }
        self.plan_exact_pair(m, &canonical_ref, &duplicate_ref);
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
                    detail: "one or both functions are nested inside a submodule or block rather than top-level items".to_owned(),
                },
                None,
                "Move nested helper to module scope before extracting.".to_owned(),
            );
        };
        let scaffold = format_signature_scaffold(canon.func);

        match check_strict_alpha_equivalence(
            canon.func,
            &canon.env.pattern_env(),
            dup.func,
            &dup.env.pattern_env(),
        ) {
            EquivalenceCheck::StrictMatch => {}
            EquivalenceCheck::LiteralOnlyDivergence(diffs) => {
                let diff_summary = diffs
                    .iter()
                    .take(4)
                    .map(|(l, r)| format!("{l} vs {r}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                return self.manual(
                    m,
                    ManualPlanReason::LiteralDivergence {
                        differing_literals: diffs,
                    },
                    Some(scaffold),
                    format!(
                        "Identical AST except literals ({diff_summary}): extract a shared helper parameterized over the differing literal values."
                    ),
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

        // Case 1: Same file -> rewrite duplicate body to delegate to canonical function.
        if canon.unit.path == dup.unit.path {
            match build_same_file_delegate_action(self.actions.len() + 1, &canon, &dup) {
                Ok(action) => {
                    self.delegated_to
                        .insert(UnitIdentity::from_ref(duplicate_ref), canonical_ref.clone());
                    self.actions.push(action);
                }
                Err(detail) => self.manual(
                    m,
                    ManualPlanReason::NotAutoExtractable {
                        detail: detail.clone(),
                    },
                    Some(scaffold),
                    format!("Skipped auto-rewrite ({detail})."),
                ),
            }
            return;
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
        let ctx = SameCrateExtractCtx {
            canonical: canon,
            duplicate: dup,
            crate_prefix: prefix_a,
            extract_to: &extract_to,
        };
        let target_key = (canonical_ref.repo.clone(), extract_to.clone());
        let existing_env = self.file_envs.get(&target_key);
        let existing_idents = self.parsed_files.get(&target_key).map(file_idents);
        let existing = match (existing_env, existing_idents.as_ref()) {
            (Some(env), Some(idents)) => Some(ExistingTarget { env, idents }),
            _ => None,
        };
        if existing.is_none() && self.sources.contains_key(&target_key) {
            return self.manual(
                m,
                ManualPlanReason::NotAutoExtractable {
                    detail: format!("existing target module `{extract_to}` failed to parse"),
                },
                Some(scaffold),
                "Fix the target module before extracting into it.".to_owned(),
            );
        }
        let target_state = self.target_modules.entry(target_key).or_default();
        match build_same_crate_module_action(
            self.actions.len() + 1,
            &ctx,
            self.sources,
            existing.as_ref(),
            target_state,
        ) {
            Ok(action) => {
                self.delegated_to
                    .insert(UnitIdentity::from_ref(canonical_ref), canonical_ref.clone());
                self.delegated_to
                    .insert(UnitIdentity::from_ref(duplicate_ref), canonical_ref.clone());
                self.actions.push(action);
            }
            Err(detail) => self.manual(
                m,
                ManualPlanReason::NotAutoExtractable {
                    detail: detail.clone(),
                },
                Some(scaffold),
                format!("Skipped cross-file auto-extract ({detail})."),
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct UnitIdentity {
    repo: String,
    path: String,
    symbol: String,
    start_line: usize,
}

impl UnitIdentity {
    fn from_ref(u: &CodeUnitRef) -> Self {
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

fn visibility_rank(u: &CodeUnitRef, parsed_files: &BTreeMap<SourceKey, syn::File>) -> u8 {
    let func = parsed_files
        .get(&(u.repo.clone(), u.path.clone()))
        .and_then(|file| find_top_level_fn(file, u));
    match func.map(|f| &f.vis) {
        Some(syn::Visibility::Public(_)) => 2,
        Some(syn::Visibility::Restricted(_)) => 1,
        Some(syn::Visibility::Inherited) | None => 0,
    }
}

fn find_top_level_fn<'a>(file: &'a syn::File, u: &CodeUnitRef) -> Option<&'a syn::ItemFn> {
    file.items.iter().find_map(|item| match item {
        syn::Item::Fn(f)
            if f.sig.ident == u.symbol && f.sig.ident.span().start().line == u.start_line =>
        {
            Some(f)
        }
        _ => None,
    })
}

fn format_signature_scaffold(func: &syn::ItemFn) -> String {
    func.sig.to_token_stream().to_string()
}

fn build_delegation_call(target_path: &str, sig: &syn::Signature) -> Result<String, String> {
    let params = extract_simple_params(sig)?;
    let args = params
        .iter()
        .map(|(name, _)| name.as_str())
        .collect::<Vec<_>>()
        .join(", ");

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

/// Build an edit replacing `site`'s body with a single delegation call.
fn delegate_body_edit(
    site: &FnSite<'_>,
    call_expr: &str,
    description: String,
) -> Result<FileEdit, String> {
    let (start_byte, end_byte) = block_byte_span(site.src, &site.func.block)?;
    let indent = line_indent_at_offset(site.src, start_byte);
    Ok(FileEdit {
        repo: site.unit.repo.clone(),
        path: site.unit.path.clone(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement: format!("{{\n{indent}    {call_expr}\n{indent}}}"),
        description,
    })
}

/// Apply `edits` (all for `path`) to `original` and render their preview diff.
fn preview(path: &str, original: Option<&str>, edits: &[&FileEdit]) -> Result<String, String> {
    let updated = apply_file_edits(original, edits)?;
    Ok(render_unified_diff(path, original.unwrap_or(""), &updated))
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
    )?;
    let edit = delegate_body_edit(
        duplicate,
        &call_expr,
        format!(
            "Delegate `{}` body to `{}`",
            duplicate.unit.symbol, canonical.unit.symbol
        ),
    )?;
    let preview_diff = preview(&duplicate.unit.path, Some(duplicate.src), &[&edit])?;

    Ok(ExtractionAction {
        id: format!("extract-{seq}"),
        kind: ExtractionActionKind::SameFileDelegate,
        canonical: canonical.unit.clone(),
        duplicate: duplicate.unit.clone(),
        summary: format!(
            "Delegate {}/{}::{} -> {}",
            duplicate.unit.repo, duplicate.unit.path, duplicate.unit.symbol, canonical.unit.symbol
        ),
        edits: vec![edit],
        preview_diff,
    })
}

fn build_same_crate_module_action(
    seq: usize,
    ctx: &SameCrateExtractCtx<'_>,
    sources: &BTreeMap<SourceKey, String>,
    existing: Option<&ExistingTarget<'_>>,
    target_state: &mut TargetModuleState,
) -> Result<ExtractionAction, String> {
    let (canonical, duplicate, extract_to) =
        (ctx.canonical.unit, ctx.duplicate.unit, ctx.extract_to);
    if extract_to == canonical.path || extract_to == duplicate.path {
        return Err("target module path matches one of the source files".to_owned());
    }

    let Some(module_segments) = module_path_from_crate_file(ctx.crate_prefix, extract_to) else {
        return Err(format!(
            "target `{extract_to}` is not a valid `.rs` module under `{}src/`",
            ctx.crate_prefix
        ));
    };

    let shared_fn_name = canonical.symbol.clone();
    let target_key = (canonical.repo.clone(), extract_to.to_owned());
    let existing_target_src = sources.get(&target_key).map(String::as_str);

    // Avoid name collisions in the target module.
    let name_taken = target_state.fn_names.contains(&shared_fn_name)
        || target_state.imports.contains_key(&shared_fn_name)
        || target_state.unimported_free.contains(&shared_fn_name)
        || existing.is_some_and(|e| e.idents.contains(&shared_fn_name))
        || existing_target_src.is_some_and(|s| s.contains(&format!("fn {shared_fn_name}(")));
    if name_taken {
        return Err(format!(
            "target module `{extract_to}` already defines or uses `{shared_fn_name}`"
        ));
    }

    // Every free name of the body must resolve identically in both source files and in
    // the target module (no local items, no differing imports/globs/trait imports).
    let canon_env = ctx.canonical.env.pattern_env();
    let dup_env = ctx.duplicate.env.pattern_env();
    let mut free_idents = free_identifiers(ctx.canonical.func, &canon_env);
    free_idents.extend(free_identifiers(ctx.duplicate.func, &dup_env));
    let needs = BodyNeeds {
        free_idents: &free_idents,
        uses_methods: uses_method_calls(ctx.canonical.func),
    };
    check_cross_file_resolution(
        (&canonical.path, ctx.canonical.env),
        (&duplicate.path, ctx.duplicate.env),
        &needs,
    )?;
    let mut added = check_target_module(ctx.canonical.env, &needs, existing, target_state)?;

    let target_call_path = format!("crate::{}::{shared_fn_name}", module_segments.join("::"));
    let canon_call = build_delegation_call(&target_call_path, &ctx.canonical.func.sig)?;
    let dup_call = build_delegation_call(&target_call_path, &ctx.duplicate.func.sig)?;

    // Slice exact original source of canonical function (with copyable attributes) and
    // promote visibility to `pub(crate)`; carry over only the canonical single-leaf imports
    // it needs, omitting leaves already imported in `existing.env` and failing safely on
    // any conflicting binding.
    let mut fn_source = extract_fn_source_as_pub_crate(ctx.canonical.src, ctx.canonical.func)?;
    if !fn_source.ends_with('\n') {
        fn_source.push('\n');
    }
    let needed_uses =
        collect_needed_uses(ctx.canonical.file, ctx.canonical.func, needs.uses_methods)?;
    let mut emit_uses = Vec::new();
    for leaf in needed_uses {
        match leaf.kind {
            FlattenedUseKind::Binding => {
                if let Some(name) = &leaf.binding {
                    if let Some(existing_target) = existing {
                        if existing_target.env.local_items.contains(name) {
                            return Err(format!(
                                "target module `{extract_to}` already defines `{name}`, conflicting with `{}`",
                                leaf.statement
                            ));
                        }
                        if let Some(existing_keys) = existing_target.env.imports.get(name) {
                            if existing_keys.contains(&leaf.env_key) {
                                continue;
                            }
                            return Err(format!(
                                "target module `{extract_to}` already imports `{name}` from a different path than `{}`",
                                leaf.statement
                            ));
                        }
                    }
                    if target_state.fn_names.contains(name) {
                        return Err(format!(
                            "target module `{extract_to}` already defines `{name}`, conflicting with `{}`",
                            leaf.statement
                        ));
                    }
                    if let Some(planned_keys) = target_state.imports.get(name)
                        && !planned_keys.contains(&leaf.env_key)
                    {
                        return Err(format!(
                            "target module `{extract_to}` already plans to import `{name}` from a different path than `{}`",
                            leaf.statement
                        ));
                    }
                    added
                        .imports
                        .entry(name.clone())
                        .or_default()
                        .insert(leaf.env_key);
                }
                emit_uses.push(leaf.statement);
            }
            FlattenedUseKind::AnonymousTrait => {
                if existing.is_some_and(|e| e.env.trait_candidates.contains(&leaf.env_key)) {
                    continue;
                }
                emit_uses.push(leaf.statement);
            }
            FlattenedUseKind::Glob => {
                if existing.is_some_and(|e| e.env.globs.contains(&leaf.env_key)) {
                    continue;
                }
                emit_uses.push(leaf.statement);
            }
        }
    }

    let target_edit = |kind: FileEditKind, replacement: String, description: String| FileEdit {
        repo: canonical.repo.clone(),
        path: extract_to.to_owned(),
        kind,
        start_byte: 0,
        end_byte: 0,
        replacement,
        description,
    };

    // 1. Structured, composable target-module edits: one `//!` header for a new module,
    //    deduplicated imports below it, and the extracted function appended.
    let mut edits = Vec::new();
    if existing_target_src.is_none() {
        edits.push(target_edit(
            FileEditKind::EnsureHeader,
            TARGET_MODULE_HEADER.to_owned(),
            format!("Ensure module header in `{extract_to}`"),
        ));
    }
    for u in emit_uses {
        let description = format!("Ensure `{u}` in `{extract_to}`");
        edits.push(target_edit(FileEditKind::EnsureImport, u, description));
    }
    edits.push(target_edit(
        FileEditKind::CreateOrAppendFile,
        fn_source,
        format!("Extract `pub(crate) fn {shared_fn_name}` into `{extract_to}`"),
    ));
    let mut diffs = vec![preview(
        extract_to,
        existing_target_src,
        &edits.iter().collect::<Vec<_>>(),
    )?];

    // 2. Wire `pub(crate) mod <top_mod>;` in crate root if this is a single-level module
    //    under `<crate_prefix>src/<name>.rs` and not already declared.
    if let [top_mod] = module_segments.as_slice()
        && let Some((root_path, root_src)) =
            find_crate_root_file(&canonical.repo, ctx.crate_prefix, sources)
        && !file_declares_mod(root_src, top_mod)
    {
        let decl_edit = FileEdit {
            repo: canonical.repo.clone(),
            path: root_path.clone(),
            kind: FileEditKind::EnsureLine,
            start_byte: 0,
            end_byte: 0,
            replacement: format!("pub(crate) mod {top_mod};\n"),
            description: format!("Declare `pub(crate) mod {top_mod};` in `{root_path}`"),
        };
        diffs.push(preview(&root_path, Some(root_src), &[&decl_edit])?);
        edits.push(decl_edit);
    }

    // 3-4. Rewrite canonical and duplicate function bodies to delegate.
    for (site, call) in [(&ctx.canonical, &canon_call), (&ctx.duplicate, &dup_call)] {
        let edit = delegate_body_edit(
            site,
            call,
            format!("Delegate `{}` to `{target_call_path}`", site.unit.symbol),
        )?;
        diffs.push(preview(&site.unit.path, Some(site.src), &[&edit])?);
        edits.push(edit);
    }

    target_state.merge(shared_fn_name, added);

    Ok(ExtractionAction {
        id: format!("extract-{seq}"),
        kind: ExtractionActionKind::SameCrateExtractToModule,
        canonical: canonical.clone(),
        duplicate: duplicate.clone(),
        summary: format!(
            "Extract {}::{} & {}::{} -> {target_call_path}",
            canonical.path, canonical.symbol, duplicate.path, duplicate.symbol
        ),
        edits,
        preview_diff: diffs.join("\n"),
    })
}

fn split_crate_src_prefix(rel_path: &str) -> Option<(&str, &str)> {
    if let Some(rest) = rel_path.strip_prefix("src/") {
        return Some(("", rest));
    }
    let idx = rel_path.find("/src/")?;
    Some((&rel_path[..=idx], &rel_path[idx + 5..]))
}

fn resolve_extract_target(crate_prefix: &str, extract_to: &str) -> String {
    let cleaned = extract_to.trim_start_matches("./").replace('\\', "/");
    if cleaned.starts_with(crate_prefix) {
        cleaned
    } else if cleaned.starts_with("src/") {
        format!("{crate_prefix}{cleaned}")
    } else {
        format!("{crate_prefix}src/{cleaned}")
    }
}

fn module_path_from_crate_file(crate_prefix: &str, target_path: &str) -> Option<Vec<String>> {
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

fn find_crate_root_file<'a>(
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

fn file_declares_mod(src: &str, mod_name: &str) -> bool {
    syn::parse_file(src).is_ok_and(|parsed| {
        parsed
            .items
            .iter()
            .any(|item| matches!(item, syn::Item::Mod(m) if m.ident == mod_name))
    })
}
