//! Cluster-first shared-helper extraction.
//!
//! An exact clone cluster becomes ONE shared helper: a deterministic reference member (most
//! visible, then earliest path and line) is checked against every other member with strict
//! alpha-equivalence and cross-file name resolution. Members that fail are left out for
//! pairwise planning (which reports why), and every valid member delegates to the single
//! helper in one atomic action. A strictly equivalent helper that already exists in the
//! target module, or that an earlier action planned into it, is reused instead of emitting
//! a duplicate definition. Pairwise cross-file and cross-crate extractions are groups of
//! two built by the same code.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use super::anti_unify::{AntiUnification, helper_name, render_helper_with_vis};
use super::cross_crate::{
    CrateCheckCtx, CrateIndependenceResult, TargetStdEnv, check_crate_independent,
    normalize_env_for_std_env,
};
use super::diff::render_unified_diff;
use super::edits::{
    FlattenedUse, FlattenedUseKind, TARGET_MODULE_HEADER, apply_file_edits, block_byte_span,
    collect_needed_uses, extract_fn_source_with_vis_and_rewrites, fn_item_start_byte,
};
use super::equivalence::{EquivalenceCheck, check_strict_alpha_equivalence, free_identifiers};
use super::methods::plan_private_inline;
use super::planner::{
    FnSite, Planner, UnitIdentity, build_delegation_call, delegate_fn_edits, find_crate_root_file,
    module_path_from_crate_file, resolve_extract_target, spans_overlap, split_crate_src_prefix,
    visibility_rank,
};
use super::resolve::{
    BodyNeeds, ExistingTarget, FileImportEnv, TargetModuleState, check_cross_file_resolution,
    check_target_module, file_idents,
};
use super::{ExtractionAction, ExtractionActionKind, FileEdit, FileEditKind, SourceKey};
use crate::index::{AnalysisReport, CodeUnitRef, ExactMatchKind};
use crate::normalize::UnitKind;

/// Visibility of a shared helper: what its callers need it to be.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum HelperVis {
    /// Callers live in the helper's own crate.
    PubCrate,
    /// Callers live in other crates.
    Pub,
}

impl HelperVis {
    fn keyword(self) -> &'static str {
        match self {
            Self::PubCrate => "pub(crate)",
            Self::Pub => "pub",
        }
    }

    /// Whether an existing function declared with `vis` is reachable from every caller.
    fn admits(self, vis: &syn::Visibility) -> bool {
        match vis {
            syn::Visibility::Public(_) => true,
            syn::Visibility::Restricted(r) => {
                self == Self::PubCrate && r.in_token.is_none() && r.path.is_ident("crate")
            }
            syn::Visibility::Inherited => false,
        }
    }

    /// Whether a helper planned with `self` serves callers needing `need`.
    fn covers(self, need: Self) -> bool {
        self == Self::Pub || need == Self::PubCrate
    }
}

/// How each rewritten member names the shared helper's module.
pub(super) enum CallStyle {
    /// `crate::<module>::<helper>` from every member.
    SameCrate,
    /// `crate::...` from members of the target crate, `::<dep ident>::...` from the others.
    CrossCrate {
        /// Crate directory prefix of the target crate.
        target_prefix: String,
        /// Member crate directory prefix -> Rust identifier naming the target crate there.
        dep_idents: BTreeMap<String, String>,
        /// External crate root identifiers verified as unconditionally compatible across
        /// source crates and the target crate.
        allowed_external_roots: BTreeSet<String>,
        /// Target crate `std` / `#![no_std]` + edition environment.
        std_env: TargetStdEnv,
    },
}

/// Where and how a group's shared helper lives.
pub(super) struct GroupTarget {
    pub(super) repo: String,
    /// Directory prefix of the crate owning the target module (`""` or ending in `/`).
    pub(super) crate_prefix: String,
    /// Repo-relative path of the target module file.
    pub(super) path: String,
    /// Module path of the target below the crate root.
    pub(super) segments: Vec<String>,
    pub(super) vis: HelperVis,
    pub(super) calls: CallStyle,
    pub(super) kind: ExtractionActionKind,
    /// Additional edits (e.g. `Cargo.toml` dependencies) the action needs.
    pub(super) extra_edits: Vec<FileEdit>,
}

impl GroupTarget {
    /// A `pub(crate)` helper in `path`, a module of the crate at `crate_prefix`.
    pub(super) fn same_crate(repo: &str, crate_prefix: &str, path: &str) -> Result<Self, String> {
        let segments = module_path_from_crate_file(crate_prefix, path).ok_or_else(|| {
            format!("target `{path}` is not a valid `.rs` module under `{crate_prefix}src/`")
        })?;
        Ok(Self {
            repo: repo.to_owned(),
            crate_prefix: crate_prefix.to_owned(),
            path: path.to_owned(),
            segments,
            vis: HelperVis::PubCrate,
            calls: CallStyle::SameCrate,
            kind: ExtractionActionKind::SameCrateExtractToModule,
            extra_edits: Vec::new(),
        })
    }

    /// Path through which a function in `member_path` calls helper `name`.
    fn call_path(&self, member_path: &str, name: &str) -> Result<String, String> {
        let root = match &self.calls {
            CallStyle::SameCrate => Cow::Borrowed("crate"),
            CallStyle::CrossCrate {
                target_prefix,
                dep_idents,
                ..
            } => {
                let prefix = split_crate_src_prefix(member_path)
                    .map(|(prefix, _)| prefix)
                    .ok_or_else(|| {
                        format!("`{member_path}` is not under a crate `src/` directory")
                    })?;
                if prefix == target_prefix {
                    Cow::Borrowed("crate")
                } else {
                    let dep = dep_idents.get(prefix).map(String::as_str).ok_or_else(|| {
                        format!("no dependency path from `{member_path}` to the target crate")
                    })?;
                    // Leading `::` forces extern-prelude lookup (Rust >= 2018) so a local
                    // `mod <dep>` in the consumer module can never silently shadow the crate.
                    Cow::Owned(format!("::{dep}"))
                }
            }
        };
        Ok(format!("{root}::{}::{name}", self.segments.join("::")))
    }
}

/// A shared helper an earlier action planned into a target module.
#[derive(Debug, Clone)]
pub(super) struct PlannedHelper {
    pub(super) name: String,
    /// Function whose original source became the helper.
    pub(super) source: CodeUnitRef,
    pub(super) vis: HelperVis,
    /// Target-module edits that create the helper; re-emitted verbatim by every action
    /// reusing it so any subset of actions still composes (identical edits apply once).
    pub(super) edits: Vec<FileEdit>,
}

/// Whether failing members abort the group or are left for pairwise planning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum GroupMode {
    /// A clone cluster: members that fail are skipped.
    Cluster,
    /// A clone pair: any failure is reported.
    Pair,
}

/// Where the group's helper comes from.
enum Helper {
    /// Emit the reference member as a new helper.
    New,
    /// Reuse a function already in the target module.
    Existing(String),
    /// Reuse a helper an earlier action planned into the target module.
    Planned(Box<PlannedHelper>),
}

impl<'a> Planner<'a> {
    /// Extract every exact same-crate function cluster spanning at least two files into ONE
    /// shared helper (only with an explicit `extract_to` target).
    pub(super) fn plan_clusters(&mut self, report: &AnalysisReport) {
        let config = self.config;
        let Some(extract_to) = config.extract_to.as_deref() else {
            return;
        };
        for cluster in &report.clusters {
            if cluster.kind != UnitKind::Function || cluster.member_count < 2 {
                continue;
            }
            // An exact cluster is one group. A weaker cluster (e.g. one whose copies sit
            // beside a `pub(crate)` helper from an earlier run, a literal variant, or a
            // near clone) still contains exact groups: members with equal strict hashes.
            let exact = cluster.exact_kind == ExactMatchKind::ExactNormalizedAst;
            let mut groups: BTreeMap<(&str, &str, &str), Vec<CodeUnitRef>> = BTreeMap::new();
            for member in &cluster.members {
                if self.is_read_only(member) {
                    continue;
                }
                let strict = if exact {
                    ""
                } else {
                    member.strict_blake3.as_str()
                };
                if !exact && strict.is_empty() {
                    continue;
                }
                if let Some((prefix, _)) = split_crate_src_prefix(&member.path) {
                    groups
                        .entry((member.repo.as_str(), prefix, strict))
                        .or_default()
                        .push(member.clone());
                }
            }
            for ((repo, prefix, _), members) in groups {
                let files: BTreeSet<&str> = members.iter().map(|m| m.path.as_str()).collect();
                if files.len() < 2 {
                    continue;
                }
                let path = resolve_extract_target(prefix, extract_to);
                let Ok(target) = GroupTarget::same_crate(repo, prefix, &path) else {
                    continue;
                };
                let members = self.canonical_order(members);
                // A group that cannot be extracted as a whole is left to pairwise
                // planning, which reports the reason per pair.
                let _ = self.extract_group(&members, &target, GroupMode::Cluster);
            }
        }
    }

    /// `members` sorted canonical-first: most visible, then earliest path and line.
    fn canonical_order(&self, mut members: Vec<CodeUnitRef>) -> Vec<CodeUnitRef> {
        members.sort_by_cached_key(|u| {
            (
                std::cmp::Reverse(visibility_rank(u, self.parsed_files)),
                u.path.clone(),
                u.start_line,
                u.symbol.clone(),
            )
        });
        members
    }

    /// Locate a top-level member function.
    fn member_site<'u>(&self, unit: &'u CodeUnitRef) -> Result<FnSite<'u>, String>
    where
        'a: 'u,
    {
        let site = self.site(unit).ok_or_else(|| {
            format!(
                "`{}` in `{}` is unavailable, unparsable, or not a unique module-level function",
                unit.symbol, unit.path
            )
        })?;
        if !site.module.is_empty() {
            return Err(format!(
                "`{}` is nested inside a submodule rather than a top-level item",
                unit.symbol
            ));
        }
        Ok(site)
    }

    /// Extract `members` (canonical-first) into one shared helper in `target`, delegating
    /// every member outside the target module, in one atomic action.
    pub(super) fn extract_group(
        &mut self,
        members: &[CodeUnitRef],
        target: &GroupTarget,
        mode: GroupMode,
    ) -> Result<(), String> {
        if members.iter().any(|m| self.is_read_only(m))
            || self.config.read_only_repos.contains(&target.repo)
        {
            return Err(format!(
                "refusing to auto-extract involving read-only repository `{}`",
                target.repo
            ));
        }
        let (reference, others) = members
            .split_first()
            .ok_or_else(|| "empty clone group".to_owned())?;
        let target_key: SourceKey = (target.repo.clone(), target.path.clone());
        let parsed: &'a BTreeMap<SourceKey, syn::File> = self.parsed_files;
        let envs: &'a BTreeMap<SourceKey, FileImportEnv> = self.file_envs;
        let sources: &'a BTreeMap<SourceKey, String> = self.sources;
        let target_src = sources.get(&target_key).map(String::as_str);
        let target_file = parsed.get(&target_key);
        let target_env = envs.get(&target_key);
        if target_src.is_some() && target_file.is_none() {
            return Err(format!(
                "existing target module `{}` failed to parse",
                target.path
            ));
        }
        let target_idents = target_file.map(file_idents);
        let existing = match (target_env, target_idents.as_ref()) {
            (Some(env), Some(idents)) => Some(ExistingTarget { env, idents }),
            _ => None,
        };

        let reference = self.member_site(reference)?;
        let mut valid = Vec::new();
        for other in others {
            match self
                .member_site(other)
                .and_then(|site| check_member(&reference, &site).map(|()| site))
            {
                Ok(site) => valid.push(site),
                Err(detail) if mode == GroupMode::Pair => return Err(detail),
                Err(_) => {}
            }
        }
        let all_sites: Vec<&FnSite<'_>> = std::iter::once(&reference).chain(&valid).collect();
        if all_sites.iter().any(|s| is_delegation_to_target(s, target))
            && all_sites
                .iter()
                .all(|s| s.unit.path == target.path || is_delegation_to_target(s, target))
        {
            return Ok(());
        }
        let rewrite: Vec<&FnSite<'_>> = all_sites
            .iter()
            .copied()
            .filter(|s| {
                s.unit.path != target.path
                    && !is_delegation_to_target(s, target)
                    && !self.rewritten.contains(&UnitIdentity::from_ref(s.unit))
            })
            .collect();
        // Equivalent copies already inside the target module are left untouched but join
        // the group, so pairwise planning never re-pairs them.
        let in_target: Vec<UnitIdentity> = all_sites
            .iter()
            .copied()
            .filter(|s| s.unit.path == target.path)
            .map(|s| UnitIdentity::from_ref(s.unit))
            .collect();

        let helper = if let Some(name) =
            find_existing_helper(&reference, target, target_file, target_env)
        {
            Helper::Existing(name)
        } else if let Some(planned) = self.find_planned_helper(&reference, &target_key, target.vis)
        {
            Helper::Planned(Box::new(planned))
        } else {
            Helper::New
        };
        let (name, target_edits, added, anchor) = match &helper {
            Helper::Existing(name) => (name.clone(), Vec::new(), None, reference.unit.clone()),
            Helper::Planned(p) => (p.name.clone(), p.edits.clone(), None, p.source.clone()),
            Helper::New => {
                if reference.unit.path == target.path {
                    return Err(format!(
                        "`{}` lives in the target module `{}` but is not visible enough to share",
                        reference.unit.symbol, target.path
                    ));
                }
                if self
                    .rewritten
                    .contains(&UnitIdentity::from_ref(reference.unit))
                {
                    return Err(format!(
                        "an earlier extraction already rewrites `{}`",
                        reference.unit.symbol
                    ));
                }
                let (edits, added) = self.new_helper_edits(
                    &reference,
                    &rewrite,
                    target,
                    existing.as_ref(),
                    target_src,
                )?;
                (
                    reference.func.sig.ident.to_string(),
                    edits,
                    Some(added),
                    reference.unit.clone(),
                )
            }
        };
        let reused = !matches!(helper, Helper::New);
        let min_members = if reused { 1 } else { 2 };
        if rewrite.len() < min_members {
            return Err(
                "no remaining duplicate is left to delegate to the shared helper".to_owned(),
            );
        }

        let mut edits = target_edits.clone();
        let decl = self.mod_decl_edit(target)?;
        edits.extend(decl.iter().cloned());
        edits.extend(target.extra_edits.iter().cloned());

        let item_spans = rewrite
            .iter()
            .map(|s| {
                let start = fn_item_start_byte(s.src, &s.func.attrs, &s.func.vis, &s.func.sig)?;
                let (_, end) = block_byte_span(s.src, &s.func.block)?;
                Ok((s.unit.path.as_str(), (start, end)))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let mut inlined = Vec::new();
        let mut first_call = None;
        for (idx, site) in rewrite.iter().enumerate() {
            let call_path = target.call_path(&site.unit.path, &name)?;
            first_call.get_or_insert_with(|| call_path.clone());
            if let Some(inline) = self.cross_file_inline(site, &call_path, idx, &item_spans) {
                edits.extend(inline);
                inlined.push(UnitIdentity::from_ref(site.unit));
                continue;
            }
            let call = build_delegation_call(&call_path, &site.func.sig, &[], &[])?;
            edits.extend(delegate_fn_edits(
                site.unit,
                site.src,
                &site.func.sig,
                &site.func.block,
                &call,
                format!("Delegate `{}` to `{call_path}`", site.unit.symbol),
            )?);
        }
        let preview_diff = self.checked_group_preview(&edits)?;

        let anchor_id = UnitIdentity::from_ref(&anchor);
        let duplicate = rewrite
            .iter()
            .map(|s| s.unit)
            .find(|u| UnitIdentity::from_ref(u) != anchor_id)
            .unwrap_or(reference.unit)
            .clone();
        let names = rewrite
            .iter()
            .map(|s| format!("{}::{}", s.unit.path, s.unit.symbol))
            .collect::<Vec<_>>()
            .join(" & ");
        let call_label = first_call.unwrap_or_default();
        let summary = if reused {
            format!("Delegate {names} -> {call_label} (reusing the existing shared helper)")
        } else {
            format!("Extract {names} -> {call_label}")
        };
        let rewritten_ids: Vec<UnitIdentity> = rewrite
            .iter()
            .map(|s| UnitIdentity::from_ref(s.unit))
            .collect();
        self.commit(ExtractionAction {
            id: format!("extract-{}", self.next_seq()),
            kind: target.kind,
            canonical: anchor.clone(),
            duplicate,
            edits,
            summary,
            preview_diff,
        })?;

        if let Helper::Existing(existing_name) = &helper {
            self.reused_helpers.insert((
                target.repo.clone(),
                target.path.clone(),
                existing_name.clone(),
            ));
        }
        if let Some(added) = added {
            self.target_modules
                .entry(target_key.clone())
                .or_default()
                .merge(name.clone(), added);
            self.planned_helpers
                .entry(target_key)
                .or_default()
                .push(PlannedHelper {
                    name,
                    source: anchor.clone(),
                    vis: target.vis,
                    edits: target_edits,
                });
        }
        if let Some(decl) = decl {
            self.planned_mod_decls
                .entry((decl.repo.clone(), decl.path.clone()))
                .or_default()
                .insert(mod_decl_name(&decl.replacement), decl.replacement.clone());
        }
        self.delegated_to
            .entry(anchor_id.clone())
            .or_insert_with(|| anchor.clone());
        for id in rewritten_ids.into_iter().chain(in_target) {
            if id != anchor_id {
                self.delegated_to.insert(id.clone(), anchor.clone());
            }
            self.rewritten.insert(id);
        }
        self.removed.extend(inlined);
        Ok(())
    }

    /// Target-module edits creating a new helper from `reference`, plus the names they add.
    fn new_helper_edits(
        &self,
        reference: &FnSite<'_>,
        members: &[&FnSite<'_>],
        target: &GroupTarget,
        existing: Option<&ExistingTarget<'_>>,
        target_src: Option<&str>,
    ) -> Result<(Vec<FileEdit>, TargetModuleState), String> {
        let path = target.path.as_str();
        let name = reference.func.sig.ident.to_string();
        let target_key = (target.repo.clone(), target.path.clone());
        let empty = TargetModuleState::default();
        let target_state = self.target_modules.get(&target_key).unwrap_or(&empty);

        // Avoid name collisions in the target module.
        let name_taken = target_state.fn_names.contains(&name)
            || target_state.imports.contains_key(&name)
            || target_state.unimported_free.contains(&name)
            || self
                .helper_names
                .get(&target_key)
                .is_some_and(|names| names.contains(&name))
            || existing.is_some_and(|e| e.idents.contains(&name))
            || target_src.is_some_and(|s| s.contains(&format!("fn {name}(")));
        if name_taken {
            return Err(format!(
                "target module `{path}` already defines or uses `{name}`"
            ));
        }

        // Every free name must resolve in the target module as in the sources (members
        // were already proven to resolve like the reference).
        let mut free_idents = free_identifiers(reference.func, &reference.env.pattern_env());
        for member in members {
            free_idents.extend(free_identifiers(member.func, &member.env.pattern_env()));
        }
        let needs = BodyNeeds::for_fn(&free_idents, reference.func);
        let needed_uses = collect_needed_uses(reference.file, reference.func, needs.uses_methods)?;
        let (effective_env, crate_check) = match &target.calls {
            CallStyle::CrossCrate {
                allowed_external_roots,
                std_env,
                ..
            } => {
                let checked = check_crate_independent(&CrateCheckCtx {
                    src: reference.src,
                    func: reference.func,
                    uses: &needed_uses,
                    free_idents: &free_idents,
                    env: &reference.env,
                    allowed_external_roots,
                    std_env: *std_env,
                })?;
                (normalize_env_for_std_env(&reference.env, *std_env), checked)
            }
            CallStyle::SameCrate => (
                Cow::Borrowed(reference.env.as_ref()),
                CrateIndependenceResult {
                    fn_span_rewrites: Vec::new(),
                    rewritten_uses: needed_uses,
                },
            ),
        };
        let mut added = check_target_module(&effective_env, &needs, existing, target_state)?;
        let emit_uses = filter_target_uses(
            path,
            crate_check.rewritten_uses,
            existing,
            target_state,
            &mut added,
        )?;

        let mut fn_source = extract_fn_source_with_vis_and_rewrites(
            reference.src,
            reference.func,
            target.vis.keyword(),
            &crate_check.fn_span_rewrites,
        )?;
        if !fn_source.ends_with('\n') {
            fn_source.push('\n');
        }
        let edits = build_target_module_edits(
            target,
            target_src.is_none(),
            emit_uses,
            fn_source,
            format!("Extract `{} fn {name}` into `{path}`", target.vis.keyword()),
        );
        Ok((edits, added))
    }

    /// Extract a cross-file or cross-crate literal-parameterized pair (`canon`, `dup`) into
    /// a single shared helper inside `target`, delegating both functions with their own
    /// literal arguments.
    pub(super) fn extract_parameterized_to_target(
        &mut self,
        canon: &FnSite<'_>,
        dup: &FnSite<'_>,
        au: &AntiUnification,
        target: &GroupTarget,
    ) -> Result<(), String> {
        if self.is_read_only(canon.unit)
            || self.is_read_only(dup.unit)
            || self.config.read_only_repos.contains(&target.repo)
        {
            return Err(format!(
                "refusing to auto-extract involving read-only repository `{}`",
                target.repo
            ));
        }
        let target_key: SourceKey = (target.repo.clone(), target.path.clone());
        let target_src = self.sources.get(&target_key).map(String::as_str);
        let target_file = self.parsed_files.get(&target_key);
        let target_env = self.file_envs.get(&target_key);
        if target_src.is_some() && target_file.is_none() {
            return Err(format!(
                "existing target module `{}` failed to parse",
                target.path
            ));
        }
        let target_idents = target_file.map(file_idents);
        let existing = match (target_env, target_idents.as_ref()) {
            (Some(env), Some(idents)) => Some(ExistingTarget { env, idents }),
            _ => None,
        };

        // Prove every free identifier in BOTH functions resolves identically across files.
        let mut free_idents = free_identifiers(canon.func, &canon.env.pattern_env());
        free_idents.extend(free_identifiers(dup.func, &dup.env.pattern_env()));
        let needs = BodyNeeds::for_fn(&free_idents, canon.func);
        check_cross_file_resolution(
            (&canon.unit.path, &canon.env),
            (&dup.unit.path, &dup.env),
            &needs,
        )?;

        let empty = TargetModuleState::default();
        let target_state = self.target_modules.get(&target_key).unwrap_or(&empty);
        let needed_uses = collect_needed_uses(canon.file, canon.func, needs.uses_methods)?;
        let (effective_env, crate_check) = match &target.calls {
            CallStyle::CrossCrate {
                allowed_external_roots,
                std_env,
                ..
            } => {
                let checked = check_crate_independent(&CrateCheckCtx {
                    src: canon.src,
                    func: canon.func,
                    uses: &needed_uses,
                    free_idents: &free_idents,
                    env: &canon.env,
                    allowed_external_roots,
                    std_env: *std_env,
                })?;
                (normalize_env_for_std_env(&canon.env, *std_env), checked)
            }
            CallStyle::SameCrate => (
                Cow::Borrowed(canon.env.as_ref()),
                CrateIndependenceResult {
                    fn_span_rewrites: Vec::new(),
                    rewritten_uses: needed_uses,
                },
            ),
        };
        let mut added =
            check_target_module(&effective_env, &needs, existing.as_ref(), target_state)?;

        // Choose a collision-free helper name in `target`, checking existing idents,
        // planned target-module symbols/imports, earlier parameterized helpers, and new
        // `use` bindings.
        let mut taken: BTreeSet<String> = BTreeSet::new();
        if let Some(e) = existing.as_ref() {
            taken.extend(e.idents.iter().cloned());
        }
        taken.extend(target_state.fn_names.iter().cloned());
        taken.extend(target_state.imports.keys().cloned());
        taken.extend(target_state.unimported_free.iter().cloned());
        for leaf in &crate_check.rewritten_uses {
            if let Some(binding) = &leaf.binding {
                taken.insert(binding.clone());
            }
        }
        let planned_helpers = self
            .helper_names
            .get(&target_key)
            .cloned()
            .unwrap_or_default();
        let name = helper_name(&canon.func.sig.ident, &taken, &planned_helpers);

        let emit_uses = filter_target_uses(
            &target.path,
            crate_check.rewritten_uses,
            existing.as_ref(),
            target_state,
            &mut added,
        )?;

        let mut fn_source = render_helper_with_vis(
            canon.src,
            canon.func,
            target.vis.keyword(),
            &name,
            au,
            "",
            &crate_check.fn_span_rewrites,
        )?;
        if !fn_source.ends_with('\n') {
            fn_source.push('\n');
        }

        let mut edits = build_target_module_edits(
            target,
            target_src.is_none(),
            emit_uses,
            fn_source,
            format!(
                "Extract parameterized `{} fn {name}` into `{}`",
                target.vis.keyword(),
                target.path
            ),
        );
        let decl = self.mod_decl_edit(target)?;
        edits.extend(decl.iter().cloned());
        edits.extend(target.extra_edits.iter().cloned());

        let canon_call_path = target.call_path(&canon.unit.path, &name)?;
        let dup_call_path = target.call_path(&dup.unit.path, &name)?;
        let canon_call =
            build_delegation_call(&canon_call_path, &canon.func.sig, &[], &au.left_args())?;
        let dup_call = build_delegation_call(&dup_call_path, &dup.func.sig, &[], &au.right_args())?;
        edits.extend(delegate_fn_edits(
            canon.unit,
            canon.src,
            &canon.func.sig,
            &canon.func.block,
            &canon_call,
            format!("Delegate `{}` to `{canon_call_path}`", canon.unit.symbol),
        )?);
        edits.extend(delegate_fn_edits(
            dup.unit,
            dup.src,
            &dup.func.sig,
            &dup.func.block,
            &dup_call,
            format!("Delegate `{}` to `{dup_call_path}`", dup.unit.symbol),
        )?);

        let preview_diff = self.checked_group_preview(&edits)?;
        let summary = format!(
            "Parameterize {}::{} & {}::{} -> {canon_call_path}({} literal parameter(s))",
            canon.unit.path,
            canon.unit.symbol,
            dup.unit.path,
            dup.unit.symbol,
            au.holes.len()
        );
        self.commit(ExtractionAction {
            id: format!("extract-{}", self.next_seq()),
            kind: target.kind,
            canonical: canon.unit.clone(),
            duplicate: dup.unit.clone(),
            edits,
            summary,
            preview_diff,
        })?;

        self.target_modules
            .entry(target_key.clone())
            .or_default()
            .merge(name.clone(), added);
        self.helper_names
            .entry(target_key)
            .or_default()
            .insert(name);
        if let Some(decl) = decl {
            self.planned_mod_decls
                .entry((decl.repo.clone(), decl.path.clone()))
                .or_default()
                .insert(mod_decl_name(&decl.replacement), decl.replacement.clone());
        }
        let canon_id = UnitIdentity::from_ref(canon.unit);
        let dup_id = UnitIdentity::from_ref(dup.unit);
        self.delegated_to.insert(dup_id.clone(), canon.unit.clone());
        self.rewritten.insert(canon_id);
        self.rewritten.insert(dup_id);
        Ok(())
    }

    /// A helper planned into `target_key` by an earlier action that `reference` may reuse.
    fn find_planned_helper(
        &self,
        reference: &FnSite<'_>,
        target_key: &SourceKey,
        vis: HelperVis,
    ) -> Option<PlannedHelper> {
        self.planned_helpers
            .get(target_key)?
            .iter()
            .find(|planned| {
                planned.vis.covers(vis)
                    && self
                        .site(&planned.source)
                        .is_some_and(|source| check_member(&source, reference).is_ok())
            })
            .cloned()
    }

    /// `<vis> mod <name>;` in the target crate root when the single-level target module is
    /// not declared there yet.
    fn mod_decl_edit(&self, target: &GroupTarget) -> Result<Option<FileEdit>, String> {
        let [top] = target.segments.as_slice() else {
            return Ok(None);
        };
        let Some((root_path, root_src)) =
            find_crate_root_file(&target.repo, &target.crate_prefix, self.sources)
        else {
            return Ok(None);
        };
        if target.vis == HelperVis::Pub && !root_path.ends_with("src/lib.rs") {
            return Err(format!(
                "crate `{}` has no `src/lib.rs` to export the shared module from",
                target.crate_prefix
            ));
        }
        let root_key = (target.repo.clone(), root_path.clone());
        let declared = self.parsed_files.get(&root_key).map_or_else(
            || {
                syn::parse_file(root_src)
                    .map_err(|e| format!("crate root `{root_path}` does not parse: {e}"))
                    .map(|file| declared_mod_vis(&file, top))
            },
            |file| Ok(declared_mod_vis(file, top)),
        )?;
        if let Some(vis) = declared {
            if target.vis == HelperVis::Pub && !matches!(vis, syn::Visibility::Public(_)) {
                return Err(format!(
                    "`{root_path}` declares `mod {top}` without `pub`, so other crates cannot reach it"
                ));
            }
            return Ok(None);
        }
        let line = format!("{} mod {top};", target.vis.keyword());
        if let Some(planned) = self
            .planned_mod_decls
            .get(&root_key)
            .and_then(|decls| decls.get(top.as_str()))
            && planned.trim() != line
        {
            return Err(format!(
                "an earlier extraction already declares `{}` in `{root_path}`",
                planned.trim()
            ));
        }
        Ok(Some(FileEdit {
            repo: target.repo.clone(),
            path: root_path.clone(),
            kind: FileEditKind::EnsureLine,
            start_byte: 0,
            end_byte: 0,
            replacement: format!("{line}\n"),
            description: format!("Declare `{line}` in `{root_path}`"),
        }))
    }

    /// With [`super::PrivateInlinePolicy::InlineCrossFilePrivate`], edits redirecting every
    /// direct call of private `site` to `call_path` and deleting it; `None` keeps the
    /// delegating stub (policy off, other references, or an edit clash).
    fn cross_file_inline(
        &self,
        site: &FnSite<'_>,
        call_path: &str,
        idx: usize,
        item_spans: &[(&str, (usize, usize))],
    ) -> Option<Vec<FileEdit>> {
        if !self.config.inline_private.inlines_cross_file() || self.is_delegation_target(site.unit)
        {
            return None;
        }
        let plan =
            plan_private_inline(site.src, site.file, &site.module, site.func, site.func).ok()?;
        let key = (site.unit.repo.clone(), site.unit.path.clone());
        let edit = |span: (usize, usize), replacement: String, description: String| FileEdit {
            repo: site.unit.repo.clone(),
            path: site.unit.path.clone(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: span.0,
            end_byte: span.1,
            replacement,
            description,
        };
        let mut edits: Vec<FileEdit> = plan
            .call_sites
            .iter()
            .map(|&span| {
                edit(
                    span,
                    call_path.to_owned(),
                    format!("Call `{call_path}` instead of `{}`", site.unit.symbol),
                )
            })
            .collect();
        edits.push(edit(
            plan.delete,
            String::new(),
            format!("Remove private duplicate `{}`", site.unit.symbol),
        ));
        let clashes = edits.iter().any(|e| {
            let span = (e.start_byte, e.end_byte);
            let inside_other_member = item_spans.iter().enumerate().any(|(j, (path, other))| {
                j != idx && *path == site.unit.path && spans_overlap(*other, span)
            });
            inside_other_member || self.span_claimed(&key, span, &e.replacement)
        });
        (!clashes).then_some(edits)
    }

    /// Apply the action's edits per file (Rust files must still parse) and render diffs in
    /// first-touched order.
    fn checked_group_preview(&self, edits: &[FileEdit]) -> Result<String, String> {
        let mut order: Vec<SourceKey> = Vec::new();
        let mut by_file: BTreeMap<SourceKey, Vec<&FileEdit>> = BTreeMap::new();
        for edit in edits {
            let key = (edit.repo.clone(), edit.path.clone());
            if !by_file.contains_key(&key) {
                order.push(key.clone());
            }
            by_file.entry(key).or_default().push(edit);
        }
        let mut diffs = Vec::new();
        for key in order {
            let original = self
                .sources
                .get(&key)
                .or_else(|| self.manifests.get(&key))
                .map(String::as_str);
            let file_edits = by_file.get(&key).map(Vec::as_slice).unwrap_or_default();
            let updated = apply_file_edits(original, file_edits)?;
            if key.1.ends_with(".rs") {
                syn::parse_file(&updated)
                    .map_err(|e| format!("rewritten `{}` does not parse: {e}", key.1))?;
            } else if key.1.ends_with(".toml") {
                toml::from_str::<toml::Value>(&updated)
                    .map_err(|e| format!("rewritten `{}` is not valid TOML: {e}", key.1))?;
            }
            diffs.push(render_unified_diff(
                &key.1,
                original.unwrap_or(""),
                &updated,
            ));
        }
        Ok(diffs.join("\n"))
    }
}

/// Unwrap a function body that consists solely of a single delegation call (with optional
/// `unsafe { ... }`, `.await`, `return`, or grouping parentheses) and return its callee path.
fn single_call_path(block: &syn::Block) -> Option<&syn::Path> {
    let [syn::Stmt::Expr(first, _)] = block.stmts.as_slice() else {
        return None;
    };
    let mut expr = first;
    loop {
        match expr {
            syn::Expr::Await(e) => expr = e.base.as_ref(),
            syn::Expr::Paren(e) => expr = e.expr.as_ref(),
            syn::Expr::Return(e) => expr = e.expr.as_deref()?,
            syn::Expr::Unsafe(e) => {
                let [syn::Stmt::Expr(inner, _)] = e.block.stmts.as_slice() else {
                    return None;
                };
                expr = inner;
            }
            syn::Expr::Call(call) => {
                let syn::Expr::Path(ep) = call.func.as_ref() else {
                    return None;
                };
                return ep.qself.is_none().then_some(&ep.path);
            }
            _ => return None,
        }
    }
}

/// Whether `site`'s body is already a single delegation call targeting `target`
/// (`crate::<segments>::<fn>(...)`, `::<dep>::<segments>::<fn>(...)`, or `self::<fn>(...)`
/// when `site` lives inside `target`).
fn is_delegation_to_target(site: &FnSite<'_>, target: &GroupTarget) -> bool {
    let Some(path) = single_call_path(&site.func.block) else {
        return false;
    };
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let has_leading = path.leading_colon.is_some();
    if site.unit.path == target.path && !has_leading && segs.len() == 2 && segs[0] == "self" {
        return true;
    }
    if segs.len() != target.segments.len() + 2 {
        return false;
    }
    if segs[1..1 + target.segments.len()] != target.segments[..] {
        return false;
    }
    match &target.calls {
        CallStyle::SameCrate => !has_leading && segs[0] == "crate",
        CallStyle::CrossCrate {
            target_prefix,
            dep_idents,
            ..
        } => {
            let Some((prefix, _)) = split_crate_src_prefix(&site.unit.path) else {
                return false;
            };
            if prefix == target_prefix {
                !has_leading && segs[0] == "crate"
            } else {
                dep_idents
                    .get(prefix)
                    .is_some_and(|dep| segs[0] == dep.as_str())
            }
        }
    }
}

/// Prove `member` is a strict alpha-equivalent clone of `reference` whose free names
/// resolve identically in both files.
fn check_member(reference: &FnSite<'_>, member: &FnSite<'_>) -> Result<(), String> {
    let (ref_pat, member_pat) = (reference.env.pattern_env(), member.env.pattern_env());
    match check_strict_alpha_equivalence(reference.func, &ref_pat, member.func, &member_pat) {
        EquivalenceCheck::StrictMatch => {}
        EquivalenceCheck::LiteralOnlyDivergence(_) => {
            return Err(format!(
                "`{}` differs from `{}` in literal values",
                member.unit.symbol, reference.unit.symbol
            ));
        }
        EquivalenceCheck::NotEquivalent(reason) => return Err(reason),
    }
    let mut free_idents = free_identifiers(reference.func, &ref_pat);
    free_idents.extend(free_identifiers(member.func, &member_pat));
    check_cross_file_resolution(
        (&reference.unit.path, &reference.env),
        (&member.unit.path, &member.env),
        &BodyNeeds::for_fn(&free_idents, reference.func),
    )
}

/// Name of a top-level function in the existing target module that is visible enough for
/// `target` and strictly equivalent to `reference` with identical name resolution.
fn find_existing_helper(
    reference: &FnSite<'_>,
    target: &GroupTarget,
    target_file: Option<&syn::File>,
    target_env: Option<&FileImportEnv>,
) -> Option<String> {
    let (file, env) = (target_file?, target_env?);
    let (ref_pat, target_pat) = (reference.env.pattern_env(), env.pattern_env());
    file.items.iter().find_map(|item| {
        let syn::Item::Fn(candidate) = item else {
            return None;
        };
        if !target.vis.admits(&candidate.vis)
            || !matches!(
                check_strict_alpha_equivalence(reference.func, &ref_pat, candidate, &target_pat),
                EquivalenceCheck::StrictMatch
            )
        {
            return None;
        }
        let mut free_idents = free_identifiers(reference.func, &ref_pat);
        free_idents.extend(free_identifiers(candidate, &target_pat));
        let needs = BodyNeeds::for_fn(&free_idents, reference.func);
        check_cross_file_resolution(
            (&reference.unit.path, &reference.env),
            (&target.path, env),
            &needs,
        )
        .ok()
        .map(|()| candidate.sig.ident.to_string())
    })
}

/// Visibility of the `mod name` item declared at the top level of `file`, if any.
fn declared_mod_vis(file: &syn::File, name: &str) -> Option<syn::Visibility> {
    file.items.iter().find_map(|item| match item {
        syn::Item::Mod(m) if m.ident == name => Some(m.vis.clone()),
        _ => None,
    })
}

/// Carry over only the canonical single-leaf imports a helper needs, omitting leaves
/// already imported by the target and failing on any conflicting binding.
fn filter_target_uses(
    path: &str,
    needed_uses: Vec<FlattenedUse>,
    existing: Option<&ExistingTarget<'_>>,
    target_state: &TargetModuleState,
    added: &mut TargetModuleState,
) -> Result<Vec<String>, String> {
    let mut emit_uses = Vec::new();
    for leaf in needed_uses {
        match leaf.kind {
            FlattenedUseKind::Binding => {
                if let Some(binding) = &leaf.binding {
                    if let Some(existing_target) = existing {
                        if existing_target.env.local_items.contains(binding) {
                            return Err(format!(
                                "target module `{path}` already defines `{binding}`, conflicting with `{}`",
                                leaf.statement
                            ));
                        }
                        if let Some(existing_keys) = existing_target.env.imports.get(binding) {
                            if existing_keys.contains(&leaf.env_key) {
                                continue;
                            }
                            return Err(format!(
                                "target module `{path}` already imports `{binding}` from a different path than `{}`",
                                leaf.statement
                            ));
                        }
                    }
                    if target_state.fn_names.contains(binding) {
                        return Err(format!(
                            "target module `{path}` already defines `{binding}`, conflicting with `{}`",
                            leaf.statement
                        ));
                    }
                    if let Some(planned_keys) = target_state.imports.get(binding)
                        && !planned_keys.contains(&leaf.env_key)
                    {
                        return Err(format!(
                            "target module `{path}` already plans to import `{binding}` from a different path than `{}`",
                            leaf.statement
                        ));
                    }
                    added
                        .imports
                        .entry(binding.clone())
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
    Ok(emit_uses)
}

/// Build the target-module edits (optional `//!` header, deduplicated imports, and
/// appended helper item).
fn build_target_module_edits(
    target: &GroupTarget,
    create_module: bool,
    emit_uses: Vec<String>,
    fn_source: String,
    append_description: String,
) -> Vec<FileEdit> {
    let path = target.path.as_str();
    let target_edit = |kind: FileEditKind, replacement: String, description: String| FileEdit {
        repo: target.repo.clone(),
        path: path.to_owned(),
        kind,
        start_byte: 0,
        end_byte: 0,
        replacement,
        description,
    };
    let mut edits = Vec::new();
    if create_module {
        if target.kind == ExtractionActionKind::NewSharedCrateExtract {
            edits.push(target_edit(
                FileEditKind::CreateFile,
                format!("{TARGET_MODULE_HEADER}\n"),
                format!("Create `{path}` with module header"),
            ));
        } else {
            edits.push(target_edit(
                FileEditKind::EnsureHeader,
                TARGET_MODULE_HEADER.to_owned(),
                format!("Ensure module header in `{path}`"),
            ));
        }
    }
    for u in emit_uses {
        let description = format!("Ensure `{u}` in `{path}`");
        edits.push(target_edit(FileEditKind::EnsureImport, u, description));
    }
    edits.push(target_edit(
        FileEditKind::CreateOrAppendFile,
        fn_source,
        append_description,
    ));
    edits
}

/// Module name of a `<vis> mod <name>;` declaration line.
fn mod_decl_name(line: &str) -> String {
    line.trim()
        .trim_end_matches(';')
        .rsplit(' ')
        .next()
        .unwrap_or_default()
        .to_owned()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::super::{
        ExtractConfig, ExtractionPlan, PrivateInlinePolicy, apply_file_edits, plan_extractions,
    };
    use super::*;
    use crate::Analyzer;
    use crate::index::{AnalysisConfig, CrossRepoPolicy};

    const LIB: &str = "pub mod a;\npub mod b;\npub mod c;\npub mod d;\n";

    fn body(name: &str, x: &str, acc: &str) -> String {
        format!(
            "use std::collections::HashMap;\n\npub fn {name}({x}: &[u8]) -> usize {{\n    let mut {acc}: HashMap<u8, usize> = HashMap::new();\n    for b in {x} {{\n        *{acc}.entry(*b).or_insert(0) += 1;\n    }}\n    {acc}.len()\n}}\n"
        )
    }

    fn run_plan(
        files: &[(&str, String)],
        config: &ExtractConfig,
    ) -> (ExtractionPlan, BTreeMap<SourceKey, String>) {
        run_plan_with(files, config, |_| {})
    }

    fn run_plan_with(
        files: &[(&str, String)],
        config: &ExtractConfig,
        edit_report: impl FnOnce(&mut AnalysisReport),
    ) -> (ExtractionPlan, BTreeMap<SourceKey, String>) {
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        let mut sources = BTreeMap::new();
        for (path, src) in files {
            analyzer.ingest_source("demo", path, src);
            sources.insert(("demo".to_owned(), (*path).to_owned()), src.clone());
        }
        let mut report = analyzer.finish();
        edit_report(&mut report);
        (plan_extractions(&report, &sources, config), sources)
    }

    fn shared(inline_private: PrivateInlinePolicy) -> ExtractConfig {
        ExtractConfig {
            extract_to: Some("src/vein_shared.rs".to_owned()),
            inline_private,
            ..ExtractConfig::default()
        }
    }

    /// Apply every action's edits to every touched file.
    fn apply_all(
        plan: &ExtractionPlan,
        sources: &BTreeMap<SourceKey, String>,
    ) -> BTreeMap<String, String> {
        let mut by_path: BTreeMap<String, Vec<&FileEdit>> = BTreeMap::new();
        for edit in plan.actions.iter().flat_map(|a| a.edits.iter()) {
            by_path.entry(edit.path.clone()).or_default().push(edit);
        }
        by_path
            .into_iter()
            .map(|(path, edits)| {
                let original = sources
                    .get(&("demo".to_owned(), path.clone()))
                    .map(String::as_str);
                let out = apply_file_edits(original, &edits).unwrap();
                assert!(syn::parse_file(&out).is_ok(), "{path}:\n{out}");
                (path, out)
            })
            .collect()
    }

    fn four_files() -> Vec<(&'static str, String)> {
        vec![
            ("src/lib.rs", LIB.to_owned()),
            ("src/a.rs", body("count_a", "xs", "m")),
            ("src/b.rs", body("count_b", "ys", "n")),
            ("src/c.rs", body("count_c", "zs", "p")),
            ("src/d.rs", body("count_d", "ws", "q")),
        ]
    }

    #[test]
    fn four_file_exact_cluster_extracts_one_helper_and_delegates_every_member() {
        let (plan, sources) = run_plan(&four_files(), &shared(PrivateInlinePolicy::KeepWrappers));
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        let action = &plan.actions[0];
        assert_eq!(action.kind, ExtractionActionKind::SameCrateExtractToModule);
        assert_eq!(action.canonical.symbol, "count_a");

        let out = apply_all(&plan, &sources);
        let target = &out["src/vein_shared.rs"];
        assert_eq!(target.matches("fn ").count(), 1, "{target}");
        assert!(
            target.contains("pub(crate) fn count_a(xs: &[u8])"),
            "{target}"
        );
        assert_eq!(
            target.matches("use std::collections::HashMap;").count(),
            1,
            "{target}"
        );
        assert!(out["src/lib.rs"].contains("pub(crate) mod vein_shared;"));
        for (path, arg) in [
            ("src/a.rs", "xs"),
            ("src/b.rs", "ys"),
            ("src/c.rs", "zs"),
            ("src/d.rs", "ws"),
        ] {
            assert!(
                out[path].contains(&format!("crate::vein_shared::count_a({arg})")),
                "{path}:\n{}",
                out[path]
            );
        }
    }

    #[test]
    fn existing_equivalent_helper_in_target_is_reused() {
        let existing = "//! Extracted shared helpers generated by `vein --extract`.\n\nuse std::collections::HashMap;\n\npub(crate) fn count_a(xs: &[u8]) -> usize {\n    let mut m: HashMap<u8, usize> = HashMap::new();\n    for b in xs {\n        *m.entry(*b).or_insert(0) += 1;\n    }\n    m.len()\n}\n";
        let mut files = four_files();
        files[0].1 = format!("{LIB}pub(crate) mod vein_shared;\n");
        files.push(("src/vein_shared.rs", existing.to_owned()));
        let (plan, sources) = run_plan(&files, &shared(PrivateInlinePolicy::KeepWrappers));
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        let action = &plan.actions[0];
        assert!(action.summary.contains("reusing"), "{}", action.summary);
        assert!(
            action
                .edits
                .iter()
                .all(|e| e.path != "src/vein_shared.rs" && e.path != "src/lib.rs")
        );
        assert_eq!(action.edits.len(), 4);
        let out = apply_all(&plan, &sources);
        for (path, arg) in [
            ("src/a.rs", "xs"),
            ("src/b.rs", "ys"),
            ("src/c.rs", "zs"),
            ("src/d.rs", "ws"),
        ] {
            assert!(
                out[path].contains(&format!("crate::vein_shared::count_a({arg})")),
                "{}",
                out[path]
            );
        }

        // A same-named but unrelated existing function blocks the cluster's helper name.
        let mut files = four_files();
        files.push((
            "src/vein_shared.rs",
            "pub(crate) fn count_a() -> usize {\n    0\n}\n".to_owned(),
        ));
        let (plan, _) = run_plan(&files, &shared(PrivateInlinePolicy::KeepWrappers));
        assert!(
            plan.actions
                .iter()
                .flat_map(|a| a.edits.iter())
                .all(|e| !e.replacement.contains("fn count_a(")),
            "{:#?}",
            plan.actions
        );
        assert!(plan.manual_plans.iter().any(|p| matches!(
            &p.reason,
            super::super::ManualPlanReason::NotAutoExtractable { detail } if detail.contains("already defines")
        )));
    }

    #[test]
    fn pairs_without_report_clusters_reuse_the_already_planned_helper() {
        // Without `report.clusters` (e.g. a schema v1 report) the pairs are planned one by
        // one: the first pair plans the helper, later pairs reuse it by re-emitting the
        // identical helper edits instead of defining `count_c`.
        let (plan, sources) = run_plan_with(
            &four_files(),
            &shared(PrivateInlinePolicy::KeepWrappers),
            |report| report.clusters.clear(),
        );
        assert_eq!(plan.actions.len(), 3, "{:#?}", plan.manual_plans);
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        assert!(
            plan.actions[1].summary.contains("reusing"),
            "{}",
            plan.actions[1].summary
        );
        let out = apply_all(&plan, &sources);
        let target = &out["src/vein_shared.rs"];
        assert_eq!(target.matches("fn ").count(), 1, "{target}");
        for path in ["src/a.rs", "src/b.rs", "src/c.rs", "src/d.rs"] {
            assert!(
                out[path].contains("crate::vein_shared::count_a("),
                "{}",
                out[path]
            );
        }
        assert_eq!(out["src/lib.rs"].matches("mod vein_shared;").count(), 1);

        // Each reusing action is self-contained: applied alone it still creates the helper.
        let alone: Vec<&FileEdit> = plan.actions[2]
            .edits
            .iter()
            .filter(|e| e.path == "src/vein_shared.rs")
            .collect();
        let rendered = apply_file_edits(None, &alone).unwrap();
        assert!(rendered.contains("pub(crate) fn count_a("), "{rendered}");
        assert!(syn::parse_file(&rendered).is_ok());
    }

    #[test]
    fn inline_cross_file_private_redirects_calls_and_removes_the_stub() {
        let private = |name: &str, x: &str, acc: &str, caller: &str| {
            format!(
                "{}\npub fn {caller}() -> usize {{\n    {name}(&[1, 2]) + {name}(&[3])\n}}\n",
                body(name, x, acc).replace("pub fn", "fn")
            )
        };
        let files = vec![
            ("src/lib.rs", "pub mod a;\npub mod b;\n".to_owned()),
            ("src/a.rs", private("count_a", "xs", "m", "use_a")),
            ("src/b.rs", private("count_b", "ys", "n", "use_b")),
        ];
        let (plan, sources) =
            run_plan(&files, &shared(PrivateInlinePolicy::InlineCrossFilePrivate));
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let out = apply_all(&plan, &sources);
        assert!(out["src/vein_shared.rs"].contains("pub(crate) fn count_a(xs: &[u8])"));
        for (path, name) in [("src/a.rs", "count_a"), ("src/b.rs", "count_b")] {
            let text = &out[path];
            assert!(!text.contains(&format!("fn {name}")), "{text}");
            assert!(
                text.contains(
                    "crate::vein_shared::count_a(&[1, 2]) + crate::vein_shared::count_a(&[3])"
                ),
                "{text}"
            );
        }

        // KeepWrappers keeps both private stubs.
        let (plan, sources) = run_plan(&files, &shared(PrivateInlinePolicy::KeepWrappers));
        let out = apply_all(&plan, &sources);
        assert!(
            out["src/b.rs"].contains(
                "fn count_b(ys: &[u8]) -> usize {\n    crate::vein_shared::count_a(ys)\n}"
            )
        );

        // A value reference or an `include!` keeps the stub of that file only.
        let mut unsafe_files = files.clone();
        unsafe_files[1]
            .1
            .push_str("pub fn ptr() -> fn(&[u8]) -> usize {\n    count_a\n}\n");
        unsafe_files[2].1.push_str("include!(\"extra.rs\");\n");
        let (plan, sources) = run_plan(
            &unsafe_files,
            &shared(PrivateInlinePolicy::InlineCrossFilePrivate),
        );
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let out = apply_all(&plan, &sources);
        assert!(
            out["src/a.rs"].contains(
                "fn count_a(xs: &[u8]) -> usize {\n    crate::vein_shared::count_a(xs)\n}"
            ),
            "{}",
            out["src/a.rs"]
        );
        assert!(
            out["src/b.rs"].contains(
                "fn count_b(ys: &[u8]) -> usize {\n    crate::vein_shared::count_a(ys)\n}"
            ),
            "{}",
            out["src/b.rs"]
        );
        assert!(out["src/a.rs"].contains("count_a(&[1, 2])"));
    }

    #[test]
    fn cluster_member_failing_resolution_is_left_out_without_aborting_the_rest() {
        let mut files = four_files();
        files[4].1 = files[4].1.replace(
            "use std::collections::HashMap;",
            "use std::collections::BTreeMap as HashMap;",
        );
        let (plan, sources) = run_plan(&files, &shared(PrivateInlinePolicy::KeepWrappers));
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let out = apply_all(&plan, &sources);
        assert!(out.contains_key("src/c.rs"));
        assert!(!out.contains_key("src/d.rs"));
        assert!(!plan.manual_plans.is_empty());
    }

    #[test]
    fn mod_decl_names_are_parsed_from_declaration_lines() {
        assert_eq!(
            mod_decl_name("pub(crate) mod vein_shared;\n"),
            "vein_shared"
        );
        assert_eq!(mod_decl_name("pub mod x;"), "x");
    }

    #[test]
    fn repeated_extract_to_on_generic_cluster_is_strictly_idempotent() {
        // Generic signature with enough tokens that even the delegating wrapper stays above
        // `min_fn_tokens` on Run 2; repeated `--extract-to` must emit 0 actions and 0 manual plans.
        let generic_fn = |name: &str, lhs: &str, rhs: &str| {
            format!(
                "use std::collections::BTreeMap;\n\npub fn {name}<K: Ord + Clone, V: Clone>({lhs}: &BTreeMap<K, V>, {rhs}: &BTreeMap<K, V>) -> BTreeMap<K, V> {{\n    let mut out = {lhs}.clone();\n    for (k, v) in {rhs} {{\n        out.insert(k.clone(), v.clone());\n    }}\n    out\n}}\n"
            )
        };
        let files = vec![
            ("src/lib.rs", LIB.to_owned()),
            ("src/a.rs", generic_fn("merge_a", "a1", "a2")),
            ("src/b.rs", generic_fn("merge_b", "b1", "b2")),
            ("src/c.rs", generic_fn("merge_c", "c1", "c2")),
            ("src/d.rs", generic_fn("merge_d", "d1", "d2")),
        ];
        let cfg = shared(PrivateInlinePolicy::KeepWrappers);
        let (plan1, sources1) = run_plan(&files, &cfg);
        assert_eq!(plan1.actions.len(), 1, "{:#?}", plan1.manual_plans);
        assert!(plan1.manual_plans.is_empty(), "{:#?}", plan1.manual_plans);
        let updated = apply_all(&plan1, &sources1);
        assert_eq!(
            updated["src/vein_shared.rs"].matches("fn ").count(),
            1,
            "{}",
            updated["src/vein_shared.rs"]
        );

        // Feed the post-Run-1 files into Run 2 with the exact same config.
        let mut round2_files: Vec<(&str, String)> = Vec::new();
        for (path, orig) in &files {
            let text = updated.get(*path).cloned().unwrap_or_else(|| orig.clone());
            round2_files.push((*path, text));
        }
        round2_files.push(("src/vein_shared.rs", updated["src/vein_shared.rs"].clone()));
        let (plan2, _) = run_plan(&round2_files, &cfg);
        assert!(plan2.actions.is_empty(), "{:#?}", plan2.actions);
        assert!(
            plan2
                .manual_plans
                .iter()
                .all(|m| m.exact_ast_match == ExactMatchKind::NearClone),
            "{:#?}",
            plan2.manual_plans
        );
    }

    #[test]
    fn cluster_leftover_under_inline_cross_file_still_produces_manual_plan() {
        let private = |name: &str, x: &str, acc: &str, caller: &str| {
            format!(
                "{}\npub fn {caller}() -> usize {{\n    {name}(&[1, 2])\n}}\n",
                body(name, x, acc).replace("pub fn", "fn")
            )
        };
        let bad_c = private("count_c", "zs", "p", "use_c").replace(
            "use std::collections::HashMap;",
            "use std::collections::BTreeMap as HashMap;",
        );
        let files = vec![
            (
                "src/lib.rs",
                "pub mod a;\npub mod b;\npub mod c;\n".to_owned(),
            ),
            ("src/a.rs", private("count_a", "xs", "m", "use_a")),
            ("src/b.rs", private("count_b", "ys", "n", "use_b")),
            ("src/c.rs", bad_c),
        ];
        let (plan, sources) =
            run_plan(&files, &shared(PrivateInlinePolicy::InlineCrossFilePrivate));
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let out = apply_all(&plan, &sources);
        assert!(
            !out["src/a.rs"].contains("fn count_a"),
            "{}",
            out["src/a.rs"]
        );
        assert!(
            !out["src/b.rs"].contains("fn count_b"),
            "{}",
            out["src/b.rs"]
        );
        assert!(
            !plan.manual_plans.is_empty(),
            "incompatible member `c` must still get a manual plan even when `a` was inlined"
        );
    }
}
