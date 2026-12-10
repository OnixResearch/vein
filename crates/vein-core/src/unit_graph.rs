//! Pure, zero-I/O unified dependency and unit graph across workspaces, owned
//! cross-repo dependencies, external registry/git crates, and `unit2nix` build plans.
//!
//! [`UnitGraph`] unifies:
//! - Cargo workspace manifests ([`WorkspaceGraph`]),
//! - `cargo metadata --format-version 1` JSON ([`UnitGraph::from_cargo_metadata_json`]), and
//! - `unit2nix` v2 `build-plan.json` ([`UnitGraph::from_unit2nix_build_plan_json`]).
//!
//! It answers file-to-unit ownership, transitive reachability, cycle prevention,
//! placement recommendations ([`UnitPlacementRecommendation`]), AST-based external
//! crate reference extraction ([`extract_external_crate_refs`]), and coherent
//! shared-library bundle planning ([`plan_shared_lib_bundles`]).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use syn::visit::Visit;

use crate::cluster::SeamCategory;
use crate::index::{AnalysisReport, CodeUnitRef, SourceRole};
use crate::normalize::UnitKind;
use crate::workspace::WorkspaceGraph;

/// Crate-name suffixes that conventionally mark a shared foundation crate.
const PREFERRED_SHARED_SUFFIXES: &[&str] = &["core", "common", "shared", "types"];

/// Exact crates.io registry index URLs recognized by Cargo.
const CRATES_IO_GIT_INDEX: &str = "registry+https://github.com/rust-lang/crates.io-index";
const CRATES_IO_SPARSE_INDEX: &str = "sparse+https://index.crates.io/";

/// Built-in / sysroot / module-relative root path segments that are never external Cargo crates.
const BUILTIN_CRATE_ROOTS: &[&str] = &[
    "std",
    "core",
    "alloc",
    "crate",
    "self",
    "super",
    "proc_macro",
    "test",
];

/// Canonical identifier of a compilation unit (package/crate) inside a repository
/// or external dependency namespace (`dep:cargo:<name>@<version>`).
#[derive(
    Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
pub struct UnitId {
    pub repo: String,
    pub unit: String,
}

impl fmt::Display for UnitId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.repo, self.unit)
    }
}

/// Classification of a dependency edge between two [`UnitNode`]s.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum DepEdgeKind {
    WorkspaceLocal,
    OwnedCrossRepo,
    ExternalRegistry,
    ExternalGit,
}

/// One directed normal dependency edge from a unit to its target unit.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct UnitDepEdge {
    pub target: UnitId,
    pub dep_key: String,
    /// Rust crate identifier under which this dependency is imported (`--extern <name>`),
    /// preserving Cargo dependency renames (e.g. `my_serde` for package `serde`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub extern_crate_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub version_req: Option<String>,
    pub kind: DepEdgeKind,
}

/// One package/crate node in the unified dependency graph.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct UnitNode {
    pub id: UnitId,
    pub manifest_path: String,
    pub root_prefix: String,
    #[serde(default)]
    pub role: SourceRole,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub version: Option<String>,
    /// `true` when this unit exposes a linkable non-proc-macro library target.
    pub is_library: bool,
    /// `true` when this unit is a `proc-macro` crate (cannot host ordinary runtime shared helpers).
    #[serde(default)]
    pub is_proc_macro: bool,
    /// Sorted, deduplicated Cargo features enabled on this unit.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub features: Vec<String>,
    pub direct_deps: Vec<UnitDepEdge>,
}

/// One minimal external Cargo dependency required by extracted shared code.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct ResolvedExternalDep {
    pub name: String,
    pub version_req: String,
}

/// Recommended placement for duplicated code across a set of consumer units.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "recommendation", rename_all = "kebab-case")]
pub enum UnitPlacementRecommendation {
    /// First-party code duplicates an existing dependency crate: reuse it directly.
    ReuseExistingDependency {
        dep: UnitId,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        dep_version: Option<String>,
        already_direct_in: Vec<UnitId>,
        needs_dep_in: Vec<UnitId>,
    },
    /// Extract duplicated code into an existing acyclic first-party library unit.
    ExtractToExistingUnit {
        target: UnitId,
        units_needing_dep: Vec<UnitId>,
        external_deps_to_add: Vec<ResolvedExternalDep>,
    },
    /// Synthesize a new minimal shared library crate consumed by all `consumers`.
    SynthesizeNewSharedLib {
        suggested_name: String,
        consumers: Vec<UnitId>,
        minimal_external_deps: Vec<ResolvedExternalDep>,
        reason: String,
    },
}

/// A coherent group of cross-unit seam clusters and co-referenced structural type
/// clusters sharing a compatible consumer set and external dependency footprint.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SharedLibBundle {
    /// First 16 hex chars of BLAKE3 over the canonical bundle identity.
    pub id: String,
    pub suggested_name: String,
    pub placement: UnitPlacementRecommendation,
    pub consumers: Vec<UnitId>,
    pub minimal_external_deps: Vec<ResolvedExternalDep>,
    pub seam_cluster_ids: Vec<String>,
    pub type_cluster_hashes: Vec<String>,
    pub symbols: Vec<String>,
    pub total_duplicated_lines: usize,
    pub total_roi_score: f64,
}

/// Unified, deterministic multi-repo and external-dependency unit graph.
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct UnitGraph {
    nodes: BTreeMap<UnitId, UnitNode>,
}

impl UnitGraph {
    /// Convert a local-only [`WorkspaceGraph`] into a [`UnitGraph`].
    pub fn from_workspace_graph(ws: &WorkspaceGraph) -> Self {
        let mut graph = Self::default();
        for krate in ws.crates() {
            let id = UnitId {
                repo: krate.repo.clone(),
                unit: krate.name.clone(),
            };
            let direct_deps = krate
                .local_deps
                .iter()
                .map(|dep| UnitDepEdge {
                    target: UnitId {
                        repo: krate.repo.clone(),
                        unit: dep.clone(),
                    },
                    dep_key: dep.clone(),
                    extern_crate_name: Some(dep.replace('-', "_")),
                    version_req: None,
                    kind: DepEdgeKind::WorkspaceLocal,
                })
                .collect();
            let node = UnitNode {
                id: id.clone(),
                manifest_path: krate.manifest_path.clone(),
                root_prefix: krate.root_prefix.clone(),
                role: SourceRole::FirstParty,
                version: None,
                is_library: ws.is_library(&krate.repo, &krate.name),
                is_proc_macro: false,
                features: Vec::new(),
                direct_deps,
            };
            graph.insert_or_merge_node(node);
        }
        graph
    }

    /// Build a unified [`UnitGraph`] purely from one or more `(repo_name, cargo_metadata_json)`
    /// payloads (`cargo metadata --format-version 1`).
    ///
    /// `owned_repo_roots` maps owned repository names to their root directory paths
    /// (e.g. `{"vein": "/home/user/git/OnixResearch/vein"}`). Workspace members map to their
    /// repo, path/git dependencies matching an owned repository map to that owned repo, and
    /// external packages map to `dep:cargo:<name>@<version>`.
    ///
    /// Only normal, unconditional runtime dependencies (`kind == null && target == null`) are
    /// added as edges so `dev-dependencies` cycles never poison cycle detection.
    pub fn from_cargo_metadata_json(
        entries: &[(&str, &str)],
        owned_repo_roots: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        let mut parsed_entries: Vec<(&str, CargoMetadata)> = Vec::with_capacity(entries.len());
        for &(repo, raw) in entries {
            let meta: CargoMetadata = serde_json::from_str(raw)
                .map_err(|e| format!("failed to parse cargo metadata JSON for `{repo}`: {e}"))?;
            parsed_entries.push((repo, meta));
        }

        // Collect all known owned repo roots (caller-provided + every entry's workspace_root).
        let mut norm_owned_roots: BTreeMap<String, String> = BTreeMap::new();
        for (repo, root) in owned_repo_roots {
            let cleaned = normalize_dir_path(root);
            if !cleaned.is_empty() {
                norm_owned_roots.insert(repo.clone(), cleaned);
            }
        }
        for (repo, meta) in &parsed_entries {
            let cleaned = normalize_dir_path(&meta.workspace_root);
            if !cleaned.is_empty() {
                norm_owned_roots
                    .entry((*repo).to_owned())
                    .or_insert(cleaned);
            }
        }

        let mut graph = Self::default();
        for (repo_name, meta) in &parsed_entries {
            ingest_cargo_metadata_entry(&mut graph, repo_name, meta, &norm_owned_roots);
        }
        Ok(graph)
    }

    /// Build a unified [`UnitGraph`] purely from one or more `(repo_name, build_plan_json)`
    /// payloads in `unit2nix` v2 format (`NixBuildPlan`, camelCase).
    ///
    /// Skips `testOnly: true` crates and `stdlib` (`-Z build-std`) crates, preserves exact
    /// `externCrateName` and resolved `features`, and marks `procMacro: true` crates as
    /// non-library (`is_library = false`).
    pub fn from_unit2nix_build_plan_json(entries: &[(&str, &str)]) -> Result<Self, String> {
        let mut parsed: Vec<(&str, Unit2NixBuildPlan)> = Vec::with_capacity(entries.len());
        let mut owned_repos: BTreeSet<String> = BTreeSet::new();
        for &(repo, raw) in entries {
            let plan: Unit2NixBuildPlan = serde_json::from_str(raw).map_err(|e| {
                format!("failed to parse unit2nix build-plan JSON for `{repo}`: {e}")
            })?;
            if plan.version != 2 {
                return Err(format!(
                    "unsupported unit2nix build-plan version {} for `{repo}` (expected 2)",
                    plan.version
                ));
            }
            owned_repos.insert(repo.to_owned());
            parsed.push((repo, plan));
        }

        let mut graph = Self::default();
        for (repo, plan) in &parsed {
            ingest_unit2nix_plan(&mut graph, repo, plan, &owned_repos);
        }
        Ok(graph)
    }

    /// Deterministically merge another [`UnitGraph`] into `self`.
    pub fn merge(&mut self, other: Self) {
        for (_, node) in other.nodes {
            self.insert_or_merge_node(node);
        }
    }

    /// All nodes in deterministic [`UnitId`] order.
    pub fn nodes(&self) -> impl Iterator<Item = &UnitNode> {
        self.nodes.values()
    }

    /// Look up one node by [`UnitId`].
    pub fn get(&self, id: &UnitId) -> Option<&UnitNode> {
        self.nodes.get(id)
    }

    /// Number of unit nodes in the graph.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether the graph contains no unit nodes.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// The unit in `repo` whose `root_prefix` most specifically contains `rel_path`.
    pub fn unit_for_file(&self, repo: &str, rel_path: &str) -> Option<&UnitNode> {
        let normalized = rel_path.replace('\\', "/");
        self.nodes
            .values()
            .filter(|n| n.id.repo == repo)
            .filter(|n| normalized.starts_with(&n.root_prefix))
            .max_by(|a, b| {
                a.root_prefix
                    .len()
                    .cmp(&b.root_prefix.len())
                    .then_with(|| b.id.unit.cmp(&a.id.unit))
            })
    }

    /// All units reachable from `from` through one or more directed dependency edges.
    pub fn transitive_deps(&self, from: &UnitId) -> BTreeSet<UnitId> {
        let mut seen = BTreeSet::new();
        let mut queue = VecDeque::from([from.clone()]);
        while let Some(current) = queue.pop_front() {
            let Some(node) = self.nodes.get(&current) else {
                continue;
            };
            for edge in &node.direct_deps {
                if seen.insert(edge.target.clone()) {
                    queue.push_back(edge.target.clone());
                }
            }
        }
        seen
    }

    /// Whether adding a dependency edge `from -> to` would introduce a cycle.
    pub fn would_create_cycle(&self, from: &UnitId, to: &UnitId) -> bool {
        from == to || self.transitive_deps(to).contains(from)
    }

    /// Recommend where duplicated code across `consumers` should live:
    /// 1. [`UnitPlacementRecommendation::ReuseExistingDependency`] if `matched_dep_units` is non-empty;
    /// 2. [`UnitPlacementRecommendation::ExtractToExistingUnit`] if an acyclic existing
    ///    first-party non-proc-macro library unit can host it;
    /// 3. [`UnitPlacementRecommendation::SynthesizeNewSharedLib`] otherwise.
    ///
    /// Returns `None` when `consumers` is empty, or when there is only 1 consumer and no
    /// matched dependency unit.
    pub fn recommend_unit_placement(
        &self,
        consumers: &[UnitId],
        matched_dep_units: &[UnitId],
        referenced_external_crates: &BTreeSet<String>,
    ) -> Option<UnitPlacementRecommendation> {
        let consumers: Vec<UnitId> = consumers
            .iter()
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if consumers.is_empty() {
            return None;
        }

        // Priority 1: reuse an already-matched dependency unit.
        let dep_candidates: Vec<UnitId> = matched_dep_units
            .iter()
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if !dep_candidates.is_empty() {
            let best_dep = dep_candidates.into_iter().min_by(|a, b| {
                let direct_a = self.direct_consumer_count(&consumers, a);
                let direct_b = self.direct_consumer_count(&consumers, b);
                let role_a = self
                    .nodes
                    .get(a)
                    .map_or(SourceRole::TransitiveDependency, |n| n.role);
                let role_b = self
                    .nodes
                    .get(b)
                    .map_or(SourceRole::TransitiveDependency, |n| n.role);
                direct_b
                    .cmp(&direct_a)
                    .then_with(|| role_a.cmp(&role_b))
                    .then_with(|| a.cmp(b))
            })?;
            let dep_version = self.nodes.get(&best_dep).and_then(|n| n.version.clone());
            let mut already_direct_in = Vec::new();
            let mut needs_dep_in = Vec::new();
            for c in &consumers {
                if self.has_direct_dep(c, &best_dep) {
                    already_direct_in.push(c.clone());
                } else {
                    needs_dep_in.push(c.clone());
                }
            }
            return Some(UnitPlacementRecommendation::ReuseExistingDependency {
                dep: best_dep,
                dep_version,
                already_direct_in,
                needs_dep_in,
            });
        }

        if consumers.len() < 2 {
            return None;
        }

        let minimal_external_deps =
            self.resolve_external_deps(&consumers, referenced_external_crates);
        let consumer_repos: BTreeSet<&str> = consumers.iter().map(|c| c.repo.as_str()).collect();
        let single_repo = consumer_repos.len() == 1;

        // Precompute transitive deps of every consumer once.
        let consumer_trans: Vec<BTreeSet<UnitId>> =
            consumers.iter().map(|c| self.transitive_deps(c)).collect();

        // Priority 2a: common first-party library already transitively depended upon by every consumer.
        let mut common: BTreeSet<UnitId> = consumer_trans.first().cloned().unwrap_or_default();
        for deps in consumer_trans.iter().skip(1) {
            common.retain(|id| deps.contains(id));
        }
        let common_targets: Vec<&UnitNode> = common
            .iter()
            .filter_map(|id| self.nodes.get(id))
            .filter(|n| n.role.is_first_party() && n.is_library && !n.is_proc_macro)
            .collect();
        if let Some(target) = self.pick_best_existing_target(
            &common_targets,
            &consumers,
            &minimal_external_deps,
            &consumer_repos,
        ) {
            return Some(self.build_extract_recommendation(
                &target.id,
                &consumers,
                &minimal_external_deps,
            ));
        }

        // Priority 2b: one of the consumers itself can host the shared code without cycles.
        // - Cross-repo: only choose a consumer if every other consumer already reaches it
        //   (avoid coupling two independent top-level repositories directly).
        // - Same-repo: any acyclic library consumer is eligible.
        let consumer_targets: Vec<&UnitNode> = consumers
            .iter()
            .filter_map(|id| self.nodes.get(id))
            .filter(|n| n.role.is_first_party() && n.is_library && !n.is_proc_macro)
            .filter(|candidate| {
                let acyclic_for_all = consumers
                    .iter()
                    .filter(|c| *c != &candidate.id)
                    .all(|c| !self.would_create_cycle(c, &candidate.id));
                if !acyclic_for_all {
                    return false;
                }
                if single_repo {
                    true
                } else {
                    consumers.iter().enumerate().all(|(idx, c)| {
                        c == &candidate.id || consumer_trans[idx].contains(&candidate.id)
                    })
                }
            })
            .collect();
        if let Some(target) = self.pick_best_existing_target(
            &consumer_targets,
            &consumers,
            &minimal_external_deps,
            &consumer_repos,
        ) {
            return Some(self.build_extract_recommendation(
                &target.id,
                &consumers,
                &minimal_external_deps,
            ));
        }

        // Priority 3: synthesize a new shared library crate.
        let suggested_name = suggest_shared_lib_name(&consumers);
        let reason = if !single_repo {
            format!(
                "consumers span {} independent repositories ({}) with no common owned library dependency",
                consumer_repos.len(),
                consumer_repos
                    .iter()
                    .copied()
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        } else {
            let names: Vec<&str> = consumers.iter().map(|c| c.unit.as_str()).collect();
            format!(
                "no acyclic existing non-proc-macro library among `{}` can host the shared code",
                names.join("`, `")
            )
        };
        Some(UnitPlacementRecommendation::SynthesizeNewSharedLib {
            suggested_name,
            consumers,
            minimal_external_deps,
            reason,
        })
    }

    /// Convenience wrapper for [`plan_shared_lib_bundles`].
    pub fn plan_shared_lib_bundles(
        &self,
        report: &AnalysisReport,
        sources: &BTreeMap<(String, String), String>,
    ) -> Vec<SharedLibBundle> {
        plan_shared_lib_bundles(report, sources, self)
    }

    fn insert_or_merge_node(&mut self, incoming: UnitNode) {
        let id = incoming.id.clone();
        match self.nodes.get_mut(&id) {
            None => {
                let mut node = incoming;
                node.features.sort();
                node.features.dedup();
                node.direct_deps.sort();
                node.direct_deps.dedup();
                self.nodes.insert(id, node);
            }
            Some(existing) => {
                // Upgrade role: FirstParty < DirectDependency < TransitiveDependency.
                if incoming.role < existing.role {
                    existing.role = incoming.role;
                    if !incoming.manifest_path.is_empty() {
                        existing.manifest_path = incoming.manifest_path;
                        existing.root_prefix = incoming.root_prefix;
                    }
                } else if existing.manifest_path.is_empty() && !incoming.manifest_path.is_empty() {
                    existing.manifest_path = incoming.manifest_path;
                    existing.root_prefix = incoming.root_prefix;
                }
                if existing.version.is_none() {
                    existing.version = incoming.version;
                }
                existing.is_proc_macro |= incoming.is_proc_macro;
                existing.is_library =
                    (existing.is_library || incoming.is_library) && !existing.is_proc_macro;
                existing.features.extend(incoming.features);
                existing.features.sort();
                existing.features.dedup();
                existing.direct_deps.extend(incoming.direct_deps);
                existing.direct_deps.sort();
                existing.direct_deps.dedup();
            }
        }
    }

    fn has_direct_dep(&self, from: &UnitId, target: &UnitId) -> bool {
        self.nodes
            .get(from)
            .is_some_and(|n| n.direct_deps.iter().any(|e| &e.target == target))
    }

    fn direct_consumer_count(&self, consumers: &[UnitId], dep: &UnitId) -> usize {
        consumers
            .iter()
            .filter(|c| self.has_direct_dep(c, dep))
            .count()
    }

    fn resolve_external_deps(
        &self,
        consumers: &[UnitId],
        referenced_crates: &BTreeSet<String>,
    ) -> Vec<ResolvedExternalDep> {
        if referenced_crates.is_empty() {
            return Vec::new();
        }
        // Package name -> candidate version requirements collected from consumer edges.
        let mut resolved: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for ident in referenced_crates {
            let mut matched_direct = false;
            for consumer in consumers {
                let Some(node) = self.nodes.get(consumer) else {
                    continue;
                };
                for edge in &node.direct_deps {
                    if !matches!(
                        edge.kind,
                        DepEdgeKind::ExternalRegistry | DepEdgeKind::ExternalGit
                    ) {
                        continue;
                    }
                    if edge_matches_crate_ident(edge, ident) {
                        matched_direct = true;
                        let req = self.effective_version_req(edge);
                        resolved
                            .entry(edge.target.unit.clone())
                            .or_default()
                            .insert(req);
                    }
                }
            }
            if !matched_direct {
                for consumer in consumers {
                    for dep_id in self.transitive_deps(consumer) {
                        let Some(dep_node) = self.nodes.get(&dep_id) else {
                            continue;
                        };
                        if !dep_node.role.is_dependency() {
                            continue;
                        }
                        if dep_node.id.unit.replace('-', "_") == *ident {
                            let req = dep_node.version.clone().unwrap_or_else(|| "*".to_owned());
                            resolved
                                .entry(dep_node.id.unit.clone())
                                .or_default()
                                .insert(req);
                        }
                    }
                }
            }
        }
        resolved
            .into_iter()
            .map(|(name, reqs)| {
                let version_req = pick_version_req(&reqs);
                ResolvedExternalDep { name, version_req }
            })
            .collect()
    }

    fn effective_version_req(&self, edge: &UnitDepEdge) -> String {
        if let Some(req) = &edge.version_req
            && !req.is_empty()
            && req != "*"
        {
            return req.clone();
        }
        self.nodes
            .get(&edge.target)
            .and_then(|n| n.version.clone())
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| "*".to_owned())
    }

    fn external_deps_missing_in(
        &self,
        target: &UnitId,
        required: &[ResolvedExternalDep],
    ) -> Vec<ResolvedExternalDep> {
        let Some(node) = self.nodes.get(target) else {
            return required.to_vec();
        };
        let existing: BTreeSet<&str> = node
            .direct_deps
            .iter()
            .filter(|e| {
                matches!(
                    e.kind,
                    DepEdgeKind::ExternalRegistry | DepEdgeKind::ExternalGit
                )
            })
            .map(|e| e.target.unit.as_str())
            .collect();
        required
            .iter()
            .filter(|d| !existing.contains(d.name.as_str()))
            .cloned()
            .collect()
    }

    fn pick_best_existing_target<'a>(
        &self,
        candidates: &[&'a UnitNode],
        consumers: &[UnitId],
        required_ext: &[ResolvedExternalDep],
        consumer_repos: &BTreeSet<&str>,
    ) -> Option<&'a UnitNode> {
        candidates.iter().copied().min_by(|a, b| {
            let same_repo_a = u8::from(!consumer_repos.contains(a.id.repo.as_str()));
            let same_repo_b = u8::from(!consumer_repos.contains(b.id.repo.as_str()));
            let missing_ext_a = self.external_deps_missing_in(&a.id, required_ext).len();
            let missing_ext_b = self.external_deps_missing_in(&b.id, required_ext).len();
            let need_dep_a = consumers
                .iter()
                .filter(|c| *c != &a.id && !self.has_direct_dep(c, &a.id))
                .count();
            let need_dep_b = consumers
                .iter()
                .filter(|c| *c != &b.id && !self.has_direct_dep(c, &b.id))
                .count();
            let pref_a = preference_rank(&a.id.unit);
            let pref_b = preference_rank(&b.id.unit);
            same_repo_a
                .cmp(&same_repo_b)
                .then_with(|| pref_a.cmp(&pref_b))
                .then_with(|| missing_ext_a.cmp(&missing_ext_b))
                .then_with(|| need_dep_a.cmp(&need_dep_b))
                .then_with(|| a.direct_deps.len().cmp(&b.direct_deps.len()))
                .then_with(|| a.id.cmp(&b.id))
        })
    }

    fn build_extract_recommendation(
        &self,
        target: &UnitId,
        consumers: &[UnitId],
        required_ext: &[ResolvedExternalDep],
    ) -> UnitPlacementRecommendation {
        let units_needing_dep: Vec<UnitId> = consumers
            .iter()
            .filter(|c| *c != target && !self.has_direct_dep(c, target))
            .cloned()
            .collect();
        let external_deps_to_add = self.external_deps_missing_in(target, required_ext);
        UnitPlacementRecommendation::ExtractToExistingUnit {
            target: target.clone(),
            units_needing_dep,
            external_deps_to_add,
        }
    }
}

fn edge_matches_crate_ident(edge: &UnitDepEdge, ident: &str) -> bool {
    edge.extern_crate_name.as_deref() == Some(ident)
        || edge.dep_key.replace('-', "_") == ident
        || edge.target.unit.replace('-', "_") == ident
}

fn pick_version_req(reqs: &BTreeSet<String>) -> String {
    reqs.iter()
        .find(|r| r.as_str() != "*")
        .or_else(|| reqs.iter().next())
        .cloned()
        .unwrap_or_else(|| "*".to_owned())
}

fn preference_rank(name: &str) -> u8 {
    let preferred = PREFERRED_SHARED_SUFFIXES.iter().any(|suffix| {
        name == *suffix
            || name
                .strip_suffix(suffix)
                .is_some_and(|stem| stem.ends_with('-') || stem.ends_with('_'))
    });
    u8::from(!preferred)
}

fn suggest_shared_lib_name(consumers: &[UnitId]) -> String {
    let repos: Vec<&str> = consumers
        .iter()
        .map(|c| c.repo.as_str())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    match repos.as_slice() {
        [only] => format!("{only}-shared"),
        [a, b] => format!("{a}-{b}-shared"),
        _ => "fleet-shared".to_owned(),
    }
}

// ---------------------------------------------------------------------------
// Cargo metadata JSON ingestion (`cargo metadata --format-version 1`)
// ---------------------------------------------------------------------------

#[derive(Debug, serde::Deserialize)]
struct CargoMetadata {
    #[serde(default)]
    packages: Vec<CargoPackage>,
    #[serde(default)]
    workspace_members: Vec<String>,
    #[serde(default)]
    workspace_root: String,
    #[serde(default)]
    resolve: Option<CargoResolve>,
}

#[derive(Debug, serde::Deserialize)]
struct CargoPackage {
    name: String,
    #[serde(default)]
    version: String,
    id: String,
    #[serde(default)]
    source: Option<String>,
    #[serde(default)]
    manifest_path: String,
    #[serde(default)]
    dependencies: Vec<CargoManifestDep>,
    #[serde(default)]
    targets: Vec<CargoTarget>,
}

#[derive(Debug, serde::Deserialize)]
struct CargoManifestDep {
    name: String,
    #[serde(default)]
    req: String,
    #[serde(default)]
    kind: Option<String>,
    #[serde(default)]
    target: Option<String>,
    #[serde(default)]
    rename: Option<String>,
}

#[derive(Debug, serde::Deserialize)]
struct CargoTarget {
    #[serde(default)]
    kind: Vec<String>,
}

#[derive(Debug, serde::Deserialize)]
struct CargoResolve {
    #[serde(default)]
    nodes: Vec<CargoResolveNode>,
}

#[derive(Debug, serde::Deserialize)]
struct CargoResolveNode {
    id: String,
    #[serde(default)]
    dependencies: Vec<String>,
    #[serde(default)]
    deps: Vec<CargoResolveDep>,
    #[serde(default)]
    features: Vec<String>,
}

#[derive(Debug, serde::Deserialize)]
struct CargoResolveDep {
    name: String,
    pkg: String,
    #[serde(default)]
    dep_kinds: Vec<CargoDepKindInfo>,
}

#[derive(Debug, serde::Deserialize)]
struct CargoDepKindInfo {
    #[serde(default)]
    kind: Option<String>,
    #[serde(default)]
    target: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ParsedCargoSource {
    Local,
    CratesIo,
    AltRegistry,
    Git {
        url: String,
        sub_dir: Option<String>,
    },
}

fn parse_cargo_source(source: Option<&str>, manifest_path: &str) -> ParsedCargoSource {
    let Some(raw) = source else {
        return ParsedCargoSource::Local;
    };
    if raw == CRATES_IO_GIT_INDEX || raw == CRATES_IO_SPARSE_INDEX {
        return ParsedCargoSource::CratesIo;
    }
    if raw.starts_with("registry+") || raw.starts_with("sparse+") {
        return ParsedCargoSource::AltRegistry;
    }
    if let Some(rest) = raw.strip_prefix("git+") {
        let (url_part, _) = rest.rsplit_once('#').unwrap_or((rest, ""));
        let (base_url, _) = url_part.split_once('?').unwrap_or((url_part, ""));
        let sub_dir = compute_git_subdir(manifest_path);
        return ParsedCargoSource::Git {
            url: base_url.to_owned(),
            sub_dir,
        };
    }
    ParsedCargoSource::AltRegistry
}

/// Extract monorepo crate subdirectory from Cargo's git checkout path
/// (`.../checkouts/<name>/<hash>/<sub_dir>/Cargo.toml`).
fn compute_git_subdir(manifest_path: &str) -> Option<String> {
    let normalized = manifest_path.replace('\\', "/");
    let parts: Vec<&str> = normalized.split('/').collect();
    let checkout_idx = parts.iter().position(|&p| p == "checkouts")?;
    let root_idx = checkout_idx + 3;
    if root_idx >= parts.len() {
        return None;
    }
    let end_idx = parts.len() - 1;
    if parts[end_idx] != "Cargo.toml" || end_idx <= root_idx {
        return None;
    }
    Some(parts[root_idx..end_idx].join("/"))
}

fn normalize_dir_path(path: &str) -> String {
    let replaced = path.replace('\\', "/");
    let trimmed = replaced.trim_end_matches('/');
    trimmed.to_owned()
}

fn relative_manifest_and_prefix(manifest_path: &str, repo_root: &str) -> (String, String) {
    let norm_manifest = manifest_path.replace('\\', "/");
    let norm_root = normalize_dir_path(repo_root);
    let rel = if !norm_root.is_empty() {
        norm_manifest
            .strip_prefix(&format!("{norm_root}/"))
            .unwrap_or(&norm_manifest)
    } else {
        &norm_manifest
    };
    let rel = rel.trim_start_matches("./");
    if rel == "Cargo.toml" {
        ("Cargo.toml".to_owned(), String::new())
    } else if let Some(prefix) = rel.strip_suffix("/Cargo.toml") {
        (rel.to_owned(), format!("{prefix}/"))
    } else {
        (rel.to_owned(), String::new())
    }
}

fn match_owned_root<'a>(
    manifest_path: &str,
    owned_roots: &'a BTreeMap<String, String>,
) -> Option<(&'a str, &'a str)> {
    let norm_manifest = manifest_path.replace('\\', "/");
    owned_roots
        .iter()
        .filter(|(_, root)| {
            !root.is_empty()
                && (norm_manifest == format!("{root}/Cargo.toml")
                    || norm_manifest.starts_with(&format!("{root}/")))
        })
        .max_by(|(repo_a, root_a), (repo_b, root_b)| {
            root_a
                .len()
                .cmp(&root_b.len())
                .then_with(|| repo_b.cmp(repo_a))
        })
        .map(|(repo, root)| (repo.as_str(), root.as_str()))
}

fn git_url_repo_candidates(url: &str) -> Vec<String> {
    let trimmed = url.trim_end_matches('/').trim_end_matches(".git");
    let normalized = trimmed.replace(':', "/");
    let parts: Vec<&str> = normalized.split('/').filter(|s| !s.is_empty()).collect();
    let mut out = Vec::new();
    if let Some(&last) = parts.last() {
        out.push(last.to_owned());
        if parts.len() >= 2 {
            out.push(format!("{}/{last}", parts[parts.len() - 2]));
        }
    }
    out
}

fn match_owned_git_repo<'a>(
    url: &str,
    owned_repos: impl Iterator<Item = &'a str>,
) -> Option<&'a str> {
    let candidates = git_url_repo_candidates(url);
    let mut best: Option<&'a str> = None;
    for repo in owned_repos {
        if candidates.iter().any(|c| c.eq_ignore_ascii_case(repo)) {
            best = Some(match best {
                Some(prev) if prev.len() >= repo.len() => prev,
                _ => repo,
            });
        }
    }
    best
}

struct MappedCargoPkg {
    id: UnitId,
    manifest_path: String,
    root_prefix: String,
    is_owned: bool,
    parsed_source: ParsedCargoSource,
}

fn map_cargo_package(
    pkg: &CargoPackage,
    repo_name: &str,
    workspace_root: &str,
    ws_members: &BTreeSet<&str>,
    owned_roots: &BTreeMap<String, String>,
) -> MappedCargoPkg {
    let parsed_source = parse_cargo_source(pkg.source.as_deref(), &pkg.manifest_path);
    if ws_members.contains(pkg.id.as_str()) {
        let (manifest_path, root_prefix) =
            relative_manifest_and_prefix(&pkg.manifest_path, workspace_root);
        return MappedCargoPkg {
            id: UnitId {
                repo: repo_name.to_owned(),
                unit: pkg.name.clone(),
            },
            manifest_path,
            root_prefix,
            is_owned: true,
            parsed_source,
        };
    }
    if matches!(parsed_source, ParsedCargoSource::Local)
        && let Some((owned_repo, owned_root)) = match_owned_root(&pkg.manifest_path, owned_roots)
    {
        let (manifest_path, root_prefix) =
            relative_manifest_and_prefix(&pkg.manifest_path, owned_root);
        return MappedCargoPkg {
            id: UnitId {
                repo: owned_repo.to_owned(),
                unit: pkg.name.clone(),
            },
            manifest_path,
            root_prefix,
            is_owned: true,
            parsed_source,
        };
    }
    if let ParsedCargoSource::Git {
        ref url,
        ref sub_dir,
        ..
    } = parsed_source
        && let Some(owned_repo) = match_owned_git_repo(url, owned_roots.keys().map(String::as_str))
    {
        let (manifest_path, root_prefix) = match sub_dir {
            Some(sub) if !sub.is_empty() => (format!("{sub}/Cargo.toml"), format!("{sub}/")),
            _ => ("Cargo.toml".to_owned(), String::new()),
        };
        return MappedCargoPkg {
            id: UnitId {
                repo: owned_repo.to_owned(),
                unit: pkg.name.clone(),
            },
            manifest_path,
            root_prefix,
            is_owned: true,
            parsed_source,
        };
    }
    let dep_repo = if pkg.version.is_empty() {
        format!("dep:cargo:{}", pkg.name)
    } else {
        format!("dep:cargo:{}@{}", pkg.name, pkg.version)
    };
    MappedCargoPkg {
        id: UnitId {
            repo: dep_repo,
            unit: pkg.name.clone(),
        },
        manifest_path: "Cargo.toml".to_owned(),
        root_prefix: String::new(),
        is_owned: false,
        parsed_source,
    }
}

fn ingest_cargo_metadata_entry(
    graph: &mut UnitGraph,
    repo_name: &str,
    meta: &CargoMetadata,
    owned_roots: &BTreeMap<String, String>,
) {
    let ws_members: BTreeSet<&str> = meta.workspace_members.iter().map(String::as_str).collect();
    let pkg_by_id: BTreeMap<&str, &CargoPackage> =
        meta.packages.iter().map(|p| (p.id.as_str(), p)).collect();
    let mapped: BTreeMap<&str, MappedCargoPkg> = meta
        .packages
        .iter()
        .map(|p| {
            (
                p.id.as_str(),
                map_cargo_package(p, repo_name, &meta.workspace_root, &ws_members, owned_roots),
            )
        })
        .collect();
    let resolve_by_id: BTreeMap<&str, &CargoResolveNode> = meta
        .resolve
        .as_ref()
        .map(|r| r.nodes.iter().map(|n| (n.id.as_str(), n)).collect())
        .unwrap_or_default();

    // Determine which package IDs are directly depended upon (normal unconditional deps)
    // by any workspace member so we distinguish DirectDependency vs TransitiveDependency.
    let mut direct_from_ws: BTreeSet<&str> = BTreeSet::new();
    for ws_id in &ws_members {
        if let Some(rnode) = resolve_by_id.get(ws_id) {
            for dep in
                normal_unconditional_resolve_deps(rnode, pkg_by_id.get(ws_id).copied(), &pkg_by_id)
            {
                direct_from_ws.insert(dep.pkg_id);
            }
        } else if let Some(pkg) = pkg_by_id.get(ws_id) {
            for d in pkg
                .dependencies
                .iter()
                .filter(|d| d.kind.is_none() && d.target.is_none())
            {
                for target_pkg in meta.packages.iter().filter(|p| p.name == d.name) {
                    direct_from_ws.insert(target_pkg.id.as_str());
                }
            }
        }
    }

    for pkg in &meta.packages {
        let Some(info) = mapped.get(pkg.id.as_str()) else {
            continue;
        };
        let role = if info.is_owned {
            SourceRole::FirstParty
        } else if direct_from_ws.contains(pkg.id.as_str()) {
            SourceRole::DirectDependency
        } else {
            SourceRole::TransitiveDependency
        };
        let is_proc_macro = pkg
            .targets
            .iter()
            .any(|t| t.kind.iter().any(|k| k == "proc-macro"));
        let is_library = !is_proc_macro
            && pkg
                .targets
                .iter()
                .any(|t| t.kind.iter().any(|k| matches!(k.as_str(), "lib" | "rlib")));
        let features = resolve_by_id
            .get(pkg.id.as_str())
            .map(|r| r.features.clone())
            .unwrap_or_default();

        let mut direct_deps = Vec::new();
        if let Some(rnode) = resolve_by_id.get(pkg.id.as_str()) {
            for resolved_dep in normal_unconditional_resolve_deps(rnode, Some(pkg), &pkg_by_id) {
                let Some(target_info) = mapped.get(resolved_dep.pkg_id) else {
                    continue;
                };
                if target_info.id == info.id {
                    continue;
                }
                let target_pkg = pkg_by_id.get(resolved_dep.pkg_id).copied();
                let manifest_dep = find_manifest_dep(
                    pkg,
                    target_pkg.map_or("", |p| p.name.as_str()),
                    resolved_dep.extern_crate_name,
                );
                let dep_key = manifest_dep
                    .map(|d| d.rename.as_deref().unwrap_or(&d.name).to_owned())
                    .unwrap_or_else(|| target_info.id.unit.clone());
                let version_req = manifest_dep
                    .map(|d| d.req.clone())
                    .filter(|r| !r.is_empty() && r != "*")
                    .or_else(|| {
                        if target_info.is_owned {
                            None
                        } else {
                            target_pkg
                                .map(|p| p.version.clone())
                                .filter(|v| !v.is_empty())
                        }
                    });
                let extern_crate_name = resolved_dep
                    .extern_crate_name
                    .map(str::to_owned)
                    .or_else(|| Some(dep_key.replace('-', "_")));
                let kind = classify_edge_kind(&info.id, target_info);
                direct_deps.push(UnitDepEdge {
                    target: target_info.id.clone(),
                    dep_key,
                    extern_crate_name,
                    version_req,
                    kind,
                });
            }
        } else {
            for d in pkg
                .dependencies
                .iter()
                .filter(|d| d.kind.is_none() && d.target.is_none())
            {
                let target_pkg = meta.packages.iter().find(|p| p.name == d.name);
                let (target_id, kind) = if let Some(tp) = target_pkg
                    && let Some(tinfo) = mapped.get(tp.id.as_str())
                {
                    (tinfo.id.clone(), classify_edge_kind(&info.id, tinfo))
                } else {
                    continue;
                };
                if target_id == info.id {
                    continue;
                }
                let dep_key = d.rename.as_deref().unwrap_or(&d.name).to_owned();
                let extern_crate_name = Some(dep_key.replace('-', "_"));
                let version_req = (!d.req.is_empty() && d.req != "*").then(|| d.req.clone());
                direct_deps.push(UnitDepEdge {
                    target: target_id,
                    dep_key,
                    extern_crate_name,
                    version_req,
                    kind,
                });
            }
        }

        let node = UnitNode {
            id: info.id.clone(),
            manifest_path: info.manifest_path.clone(),
            root_prefix: info.root_prefix.clone(),
            role,
            version: (!pkg.version.is_empty()).then(|| pkg.version.clone()),
            is_library,
            is_proc_macro,
            features,
            direct_deps,
        };
        graph.insert_or_merge_node(node);
    }
}

struct NormalResolveDep<'a> {
    pkg_id: &'a str,
    extern_crate_name: Option<&'a str>,
}

fn normal_unconditional_resolve_deps<'a>(
    rnode: &'a CargoResolveNode,
    pkg: Option<&'a CargoPackage>,
    pkg_by_id: &BTreeMap<&'a str, &'a CargoPackage>,
) -> Vec<NormalResolveDep<'a>> {
    if !rnode.deps.is_empty() {
        return rnode
            .deps
            .iter()
            .filter(|d| {
                if d.dep_kinds.is_empty() {
                    true
                } else {
                    d.dep_kinds
                        .iter()
                        .any(|dk| dk.kind.is_none() && dk.target.is_none())
                }
            })
            .map(|d| NormalResolveDep {
                pkg_id: d.pkg.as_str(),
                extern_crate_name: (!d.name.is_empty()).then_some(d.name.as_str()),
            })
            .collect();
    }
    // Fallback for minimal resolve nodes carrying only `dependencies: Vec<String>`.
    // Bypass filtering ONLY when the manifest declares no `dependencies` metadata at all;
    // when manifest deps are present, require an exact package-name match against normal
    // unconditional deps so dev-only/build-only deps never leak into the graph.
    let allowed_normal_names: Option<BTreeSet<&str>> =
        pkg.filter(|p| !p.dependencies.is_empty()).map(|p| {
            p.dependencies
                .iter()
                .filter(|d| d.kind.is_none() && d.target.is_none())
                .map(|d| d.name.as_str())
                .collect()
        });
    rnode
        .dependencies
        .iter()
        .filter(|dep_id| {
            allowed_normal_names.as_ref().is_none_or(|names| {
                pkg_by_id
                    .get(dep_id.as_str())
                    .is_some_and(|target| names.contains(target.name.as_str()))
            })
        })
        .map(|dep_id| NormalResolveDep {
            pkg_id: dep_id.as_str(),
            extern_crate_name: None,
        })
        .collect()
}

fn find_manifest_dep<'a>(
    pkg: &'a CargoPackage,
    target_pkg_name: &str,
    extern_crate_name: Option<&str>,
) -> Option<&'a CargoManifestDep> {
    let normal = || {
        pkg.dependencies
            .iter()
            .filter(|d| d.kind.is_none() && d.target.is_none())
    };
    if let Some(ext) = extern_crate_name
        && let Some(found) = normal().find(|d| {
            d.name == target_pkg_name
                && d.rename.as_deref().unwrap_or(&d.name).replace('-', "_") == ext
        })
    {
        return Some(found);
    }
    normal().find(|d| d.name == target_pkg_name)
}

fn classify_edge_kind(from: &UnitId, target: &MappedCargoPkg) -> DepEdgeKind {
    if target.id.repo == from.repo {
        DepEdgeKind::WorkspaceLocal
    } else if target.is_owned {
        DepEdgeKind::OwnedCrossRepo
    } else if matches!(target.parsed_source, ParsedCargoSource::Git { .. }) {
        DepEdgeKind::ExternalGit
    } else {
        DepEdgeKind::ExternalRegistry
    }
}

// ---------------------------------------------------------------------------
// `unit2nix` v2 `build-plan.json` ingestion
// ---------------------------------------------------------------------------

#[derive(Debug, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
struct Unit2NixBuildPlan {
    version: u32,
    #[serde(default)]
    workspace_members: BTreeMap<String, String>,
    #[serde(default)]
    crates: BTreeMap<String, Unit2NixCrate>,
}

#[derive(Debug, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
struct Unit2NixCrate {
    crate_name: String,
    #[serde(default)]
    version: String,
    #[serde(default)]
    source: Option<Unit2NixSource>,
    #[serde(default)]
    features: Vec<String>,
    #[serde(default)]
    dependencies: Vec<Unit2NixDep>,
    #[serde(default)]
    test_only: bool,
    #[serde(default)]
    proc_macro: bool,
    #[serde(default)]
    lib_path: Option<String>,
    #[serde(default)]
    lib_crate_types: Vec<String>,
}

#[derive(Debug, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
struct Unit2NixDep {
    package_id: String,
    extern_crate_name: String,
}

#[derive(Debug, serde::Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case")]
enum Unit2NixSource {
    CratesIo,
    Registry {},
    Local {
        path: String,
    },
    Stdlib {},
    Git {
        url: String,
        #[serde(rename = "subDir", default)]
        sub_dir: Option<String>,
    },
}

struct MappedNixCrate {
    id: UnitId,
    manifest_path: String,
    root_prefix: String,
    is_owned: bool,
    is_git: bool,
}

fn ingest_unit2nix_plan(
    graph: &mut UnitGraph,
    repo_name: &str,
    plan: &Unit2NixBuildPlan,
    owned_repos: &BTreeSet<String>,
) {
    let ws_pkg_ids: BTreeSet<&str> = plan
        .workspace_members
        .values()
        .map(String::as_str)
        .collect();
    let mut mapped: BTreeMap<&str, MappedNixCrate> = BTreeMap::new();

    for (pkg_id, krate) in &plan.crates {
        if krate.test_only || matches!(krate.source, Some(Unit2NixSource::Stdlib { .. })) {
            continue;
        }
        let entry = map_unit2nix_crate(pkg_id, krate, repo_name, &ws_pkg_ids, owned_repos);
        mapped.insert(pkg_id.as_str(), entry);
    }

    let mut direct_from_ws: BTreeSet<&str> = BTreeSet::new();
    for ws_id in &ws_pkg_ids {
        if let Some(krate) = plan.crates.get(*ws_id) {
            if krate.test_only {
                continue;
            }
            for dep in &krate.dependencies {
                direct_from_ws.insert(dep.package_id.as_str());
            }
        }
    }

    for (pkg_id, krate) in &plan.crates {
        let Some(info) = mapped.get(pkg_id.as_str()) else {
            continue;
        };
        let role = if info.is_owned {
            SourceRole::FirstParty
        } else if direct_from_ws.contains(pkg_id.as_str()) {
            SourceRole::DirectDependency
        } else {
            SourceRole::TransitiveDependency
        };
        let is_proc_macro = krate.proc_macro;
        let has_lib_target = if krate.lib_crate_types.is_empty() {
            krate.lib_path.is_some()
        } else {
            krate
                .lib_crate_types
                .iter()
                .any(|k| matches!(k.as_str(), "lib" | "rlib"))
        };
        let is_library = !is_proc_macro && has_lib_target;

        let mut direct_deps = Vec::new();
        for dep in &krate.dependencies {
            let Some(target_info) = mapped.get(dep.package_id.as_str()) else {
                continue;
            };
            if target_info.id == info.id {
                continue;
            }
            let target_krate = plan.crates.get(&dep.package_id);
            let kind = if target_info.id.repo == info.id.repo {
                DepEdgeKind::WorkspaceLocal
            } else if target_info.is_owned {
                DepEdgeKind::OwnedCrossRepo
            } else if target_info.is_git {
                DepEdgeKind::ExternalGit
            } else {
                DepEdgeKind::ExternalRegistry
            };
            let version_req = if target_info.is_owned {
                None
            } else {
                target_krate
                    .map(|k| k.version.clone())
                    .filter(|v| !v.is_empty())
            };
            direct_deps.push(UnitDepEdge {
                target: target_info.id.clone(),
                dep_key: target_info.id.unit.clone(),
                extern_crate_name: (!dep.extern_crate_name.is_empty())
                    .then(|| dep.extern_crate_name.clone()),
                version_req,
                kind,
            });
        }

        let node = UnitNode {
            id: info.id.clone(),
            manifest_path: info.manifest_path.clone(),
            root_prefix: info.root_prefix.clone(),
            role,
            version: (!krate.version.is_empty()).then(|| krate.version.clone()),
            is_library,
            is_proc_macro,
            features: krate.features.clone(),
            direct_deps,
        };
        graph.insert_or_merge_node(node);
    }
}

fn map_unit2nix_crate(
    pkg_id: &str,
    krate: &Unit2NixCrate,
    repo_name: &str,
    ws_pkg_ids: &BTreeSet<&str>,
    owned_repos: &BTreeSet<String>,
) -> MappedNixCrate {
    let normalize_local = |path: &str| -> (String, String) {
        let cleaned = path.replace('\\', "/");
        let trimmed = cleaned.trim_matches('/');
        if trimmed.is_empty() || trimmed == "." {
            ("Cargo.toml".to_owned(), String::new())
        } else {
            let trimmed = trimmed.trim_start_matches("./");
            if trimmed.is_empty() || trimmed == "." {
                ("Cargo.toml".to_owned(), String::new())
            } else {
                (format!("{trimmed}/Cargo.toml"), format!("{trimmed}/"))
            }
        }
    };

    if ws_pkg_ids.contains(pkg_id) {
        let (manifest_path, root_prefix) = match &krate.source {
            Some(Unit2NixSource::Local { path }) => normalize_local(path),
            _ => ("Cargo.toml".to_owned(), String::new()),
        };
        return MappedNixCrate {
            id: UnitId {
                repo: repo_name.to_owned(),
                unit: krate.crate_name.clone(),
            },
            manifest_path,
            root_prefix,
            is_owned: true,
            is_git: false,
        };
    }

    match &krate.source {
        Some(Unit2NixSource::Local { path }) => {
            let cleaned = path.replace('\\', "/");
            let is_absolute = cleaned.starts_with('/')
                || (cleaned.len() >= 2
                    && cleaned.as_bytes()[0].is_ascii_alphabetic()
                    && cleaned.as_bytes()[1] == b':');
            let escapes_root = cleaned.split('/').any(|seg| seg == "..");
            if is_absolute || escapes_root {
                let dep_repo = if krate.version.is_empty() {
                    format!("dep:cargo:{}", krate.crate_name)
                } else {
                    format!("dep:cargo:{}@{}", krate.crate_name, krate.version)
                };
                MappedNixCrate {
                    id: UnitId {
                        repo: dep_repo,
                        unit: krate.crate_name.clone(),
                    },
                    manifest_path: "Cargo.toml".to_owned(),
                    root_prefix: String::new(),
                    is_owned: false,
                    is_git: false,
                }
            } else {
                let (manifest_path, root_prefix) = normalize_local(path);
                MappedNixCrate {
                    id: UnitId {
                        repo: repo_name.to_owned(),
                        unit: krate.crate_name.clone(),
                    },
                    manifest_path,
                    root_prefix,
                    is_owned: true,
                    is_git: false,
                }
            }
        }
        Some(Unit2NixSource::Git { url, sub_dir, .. }) => {
            if let Some(owned_repo) =
                match_owned_git_repo(url, owned_repos.iter().map(String::as_str))
            {
                let (manifest_path, root_prefix) = match sub_dir {
                    Some(sub) if !sub.is_empty() => {
                        let clean = sub.trim_matches('/');
                        (format!("{clean}/Cargo.toml"), format!("{clean}/"))
                    }
                    _ => ("Cargo.toml".to_owned(), String::new()),
                };
                MappedNixCrate {
                    id: UnitId {
                        repo: owned_repo.to_owned(),
                        unit: krate.crate_name.clone(),
                    },
                    manifest_path,
                    root_prefix,
                    is_owned: true,
                    is_git: true,
                }
            } else {
                let dep_repo = if krate.version.is_empty() {
                    format!("dep:cargo:{}", krate.crate_name)
                } else {
                    format!("dep:cargo:{}@{}", krate.crate_name, krate.version)
                };
                MappedNixCrate {
                    id: UnitId {
                        repo: dep_repo,
                        unit: krate.crate_name.clone(),
                    },
                    manifest_path: "Cargo.toml".to_owned(),
                    root_prefix: String::new(),
                    is_owned: false,
                    is_git: true,
                }
            }
        }
        Some(Unit2NixSource::CratesIo | Unit2NixSource::Registry { .. })
        | Some(Unit2NixSource::Stdlib { .. })
        | None => {
            let dep_repo = if krate.version.is_empty() {
                format!("dep:cargo:{}", krate.crate_name)
            } else {
                format!("dep:cargo:{}@{}", krate.crate_name, krate.version)
            };
            MappedNixCrate {
                id: UnitId {
                    repo: dep_repo,
                    unit: krate.crate_name.clone(),
                },
                manifest_path: "Cargo.toml".to_owned(),
                root_prefix: String::new(),
                is_owned: false,
                is_git: false,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// AST-based external crate reference extraction
// ---------------------------------------------------------------------------

/// Inspect `source` and the code unit `unit` with `syn` to return every external
/// root crate identifier referenced by `unit` (excluding `std`, `core`, `alloc`,
/// `crate`, `self`, `super`, `proc_macro`, and locally declared modules/types).
pub fn extract_external_crate_refs(source: &str, unit: &CodeUnitRef) -> BTreeSet<String> {
    let Ok(file) = syn::parse_file(source) else {
        return BTreeSet::new();
    };
    let mut env = ImportScope::default();
    env.collect_items(&file.items);

    if unit.kind == UnitKind::File {
        let mut collector = RefCollector::new(&env);
        collector.visit_file(&file);
        return collector.refs;
    }

    let mut finder = UnitRefFinder {
        target_start: unit.start_line,
        target_end: unit.end_line,
        target_leaf: unit.symbol.rsplit("::").next().unwrap_or(&unit.symbol),
        scopes: vec![env],
        found: false,
        refs: BTreeSet::new(),
    };
    finder.visit_items(&file.items);
    finder.refs
}

#[derive(Debug, Clone, Default)]
struct ImportScope {
    /// Local imported symbol or alias -> root external crate ident.
    imported: BTreeMap<String, String>,
    /// Locally declared module names (`mod foo;`, `mod foo { ... }`).
    local_modules: BTreeSet<String>,
    /// Locally declared type/trait/const/fn names so `LocalType::method` isn't mistaken for a crate.
    local_items: BTreeSet<String>,
}

impl ImportScope {
    fn collect_items(&mut self, items: &[syn::Item]) {
        for item in items {
            match item {
                syn::Item::Use(u) => collect_use_tree(&u.tree, None, &mut self.imported),
                syn::Item::Mod(m) => {
                    self.local_modules.insert(m.ident.to_string());
                }
                syn::Item::Struct(s) => {
                    self.local_items.insert(s.ident.to_string());
                }
                syn::Item::Enum(e) => {
                    self.local_items.insert(e.ident.to_string());
                }
                syn::Item::Trait(t) => {
                    self.local_items.insert(t.ident.to_string());
                }
                syn::Item::Type(t) => {
                    self.local_items.insert(t.ident.to_string());
                }
                syn::Item::Union(u) => {
                    self.local_items.insert(u.ident.to_string());
                }
                syn::Item::ExternCrate(ec) => {
                    let root = ec.ident.to_string();
                    if !is_builtin_root(&root) {
                        let local = ec
                            .rename
                            .as_ref()
                            .map_or_else(|| root.clone(), |(_, alias)| alias.to_string());
                        self.imported.insert(local, root);
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_stmts(&mut self, stmts: &[syn::Stmt]) {
        for stmt in stmts {
            if let syn::Stmt::Item(item) = stmt {
                self.collect_items(std::slice::from_ref(item));
            }
        }
    }

    fn lookup_import(&self, ident: &str) -> Option<&str> {
        self.imported.get(ident).map(String::as_str)
    }
}

fn is_builtin_root(ident: &str) -> bool {
    BUILTIN_CRATE_ROOTS.contains(&ident)
}

fn collect_use_tree(tree: &syn::UseTree, root: Option<&str>, out: &mut BTreeMap<String, String>) {
    match tree {
        syn::UseTree::Path(p) => {
            let seg = p.ident.to_string();
            let next_root = match root {
                Some(r) => r,
                None => {
                    if is_builtin_root(&seg) {
                        return;
                    }
                    seg.as_str()
                }
            };
            collect_use_tree(&p.tree, Some(next_root), out);
        }
        syn::UseTree::Name(n) => {
            let name = n.ident.to_string();
            let crate_root = match root {
                Some(r) => r.to_owned(),
                None => {
                    if is_builtin_root(&name) {
                        return;
                    }
                    name.clone()
                }
            };
            if name != "self" {
                out.insert(name, crate_root);
            }
        }
        syn::UseTree::Rename(r) => {
            let orig = r.ident.to_string();
            let alias = r.rename.to_string();
            let crate_root = match root {
                Some(rt) => rt.to_owned(),
                None => {
                    if is_builtin_root(&orig) {
                        return;
                    }
                    orig
                }
            };
            if alias != "_" {
                out.insert(alias, crate_root);
            }
        }
        syn::UseTree::Group(g) => {
            for item in &g.items {
                if let syn::UseTree::Name(n) = item
                    && n.ident == "self"
                {
                    if let Some(rt) = root {
                        out.insert(rt.to_owned(), rt.to_owned());
                    }
                    continue;
                }
                collect_use_tree(item, root, out);
            }
        }
        syn::UseTree::Glob(_) => {
            if let Some(rt) = root {
                out.insert(rt.to_owned(), rt.to_owned());
            }
        }
    }
}

struct UnitRefFinder<'a> {
    target_start: usize,
    target_end: usize,
    target_leaf: &'a str,
    scopes: Vec<ImportScope>,
    found: bool,
    refs: BTreeSet<String>,
}

impl UnitRefFinder<'_> {
    fn merged_scope(&self) -> ImportScope {
        let mut merged = ImportScope::default();
        for s in &self.scopes {
            merged.imported.extend(s.imported.clone());
            merged.local_modules.extend(s.local_modules.clone());
            merged.local_items.extend(s.local_items.clone());
        }
        merged
    }

    fn matches_span(&self, sig: &syn::Signature, body: &syn::Block) -> bool {
        let start = sig.ident.span().start().line;
        let end = body.brace_token.span.close().end().line;
        if start == self.target_start {
            return true;
        }
        // Handle sub-function blocks enclosed by this function/method.
        start <= self.target_start && self.target_end <= end
    }

    fn collect_fn_refs(
        &mut self,
        attrs: &[syn::Attribute],
        sig: &syn::Signature,
        body: &syn::Block,
    ) {
        let mut scope = self.merged_scope();
        scope.collect_stmts(&body.stmts);
        let mut collector = RefCollector::new(&scope);
        for attr in attrs {
            collector.visit_attribute(attr);
        }
        collector.visit_signature(sig);
        collector.visit_block(body);
        self.refs.extend(collector.refs);
        self.found = true;
    }

    fn visit_items(&mut self, items: &[syn::Item]) {
        for item in items {
            if self.found {
                return;
            }
            match item {
                syn::Item::Fn(f) => {
                    if self.matches_span(&f.sig, &f.block) {
                        self.collect_fn_refs(&f.attrs, &f.sig, &f.block);
                        return;
                    }
                    // Check nested items inside the function body.
                    let mut nested = ImportScope::default();
                    nested.collect_stmts(&f.block.stmts);
                    self.scopes.push(nested);
                    for stmt in &f.block.stmts {
                        if let syn::Stmt::Item(inner) = stmt {
                            self.visit_items(std::slice::from_ref(inner));
                        }
                    }
                    self.scopes.pop();
                }
                syn::Item::Impl(imp) => {
                    for imp_item in &imp.items {
                        if let syn::ImplItem::Fn(m) = imp_item
                            && self.matches_span(&m.sig, &m.block)
                        {
                            self.collect_fn_refs(&m.attrs, &m.sig, &m.block);
                            return;
                        }
                    }
                }
                syn::Item::Trait(tr) => {
                    for tr_item in &tr.items {
                        if let syn::TraitItem::Fn(m) = tr_item
                            && let Some(body) = &m.default
                            && self.matches_span(&m.sig, body)
                        {
                            self.collect_fn_refs(&m.attrs, &m.sig, body);
                            return;
                        }
                    }
                }
                syn::Item::Mod(m) => {
                    if let Some((_, inner_items)) = &m.content {
                        let mut mod_scope = ImportScope::default();
                        mod_scope.collect_items(inner_items);
                        self.scopes.push(mod_scope);
                        self.visit_items(inner_items);
                        self.scopes.pop();
                    }
                }
                _ => {}
            }
        }
        // Fallback: if exact line didn't match (e.g. synthetic unit metadata), match by leaf ident.
        if !self.found && !self.target_leaf.is_empty() {
            for item in items {
                if let syn::Item::Fn(f) = item
                    && f.sig.ident == self.target_leaf
                {
                    self.collect_fn_refs(&f.attrs, &f.sig, &f.block);
                    return;
                }
            }
        }
    }
}

struct RefCollector<'a> {
    scope: &'a ImportScope,
    refs: BTreeSet<String>,
}

impl<'a> RefCollector<'a> {
    fn new(scope: &'a ImportScope) -> Self {
        Self {
            scope,
            refs: BTreeSet::new(),
        }
    }

    fn inspect_path(&mut self, path: &syn::Path) {
        let Some(first_seg) = path.segments.first() else {
            return;
        };
        let first = first_seg.ident.to_string();
        if let Some(crate_root) = self.scope.lookup_import(&first) {
            if !is_builtin_root(crate_root) {
                self.refs.insert(crate_root.to_owned());
            }
            return;
        }
        if is_builtin_root(&first) {
            return;
        }
        if path.leading_colon.is_some() {
            self.refs.insert(first);
            return;
        }
        if path.segments.len() >= 2
            && !self.scope.local_modules.contains(&first)
            && !self.scope.local_items.contains(&first)
            && first
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_lowercase() || c == '_')
        {
            self.refs.insert(first);
        }
    }
}

impl<'ast> Visit<'ast> for RefCollector<'_> {
    fn visit_path(&mut self, node: &'ast syn::Path) {
        self.inspect_path(node);
        syn::visit::visit_path(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        self.inspect_path(&node.path);
        syn::visit::visit_macro(self, node);
    }
}

// ---------------------------------------------------------------------------
// Shared-library bundle planner
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum BundleGroupKey {
    ReuseDep {
        dep: UnitId,
        consumers: Vec<UnitId>,
    },
    ExtractExisting {
        target: UnitId,
    },
    SynthesizeNew {
        consumers: Vec<UnitId>,
        ext_dep_names: Vec<String>,
    },
}

#[derive(Default)]
struct BundleAccumulator {
    consumers: BTreeSet<UnitId>,
    matched_deps: BTreeSet<UnitId>,
    ext_crates: BTreeSet<String>,
    seam_cluster_ids: BTreeSet<String>,
    type_cluster_hashes: BTreeSet<String>,
    symbols: BTreeSet<String>,
    total_duplicated_lines: usize,
    total_roi_score: f64,
}

/// Group cross-unit seam clusters and co-referenced structural type clusters by
/// compatible consumer set and external dependency footprint into actionable
/// [`SharedLibBundle`] proposals.
pub fn plan_shared_lib_bundles(
    report: &AnalysisReport,
    sources: &BTreeMap<(String, String), String>,
    graph: &UnitGraph,
) -> Vec<SharedLibBundle> {
    let mut groups: BTreeMap<BundleGroupKey, BundleAccumulator> = BTreeMap::new();

    for cluster in &report.clusters {
        if matches!(
            cluster.category,
            SeamCategory::TraitBoilerplate | SeamCategory::SyncedMirror
        ) {
            continue;
        }
        let mut consumers: BTreeSet<UnitId> = BTreeSet::new();
        let mut matched_deps: BTreeSet<UnitId> = BTreeSet::new();
        for m in &cluster.members {
            let Some(node) = graph.unit_for_file(&m.repo, &m.path) else {
                continue;
            };
            if m.role.is_dependency() || node.role.is_dependency() {
                matched_deps.insert(node.id.clone());
            } else {
                consumers.insert(node.id.clone());
            }
        }
        if consumers.is_empty() || (consumers.len() < 2 && matched_deps.is_empty()) {
            continue;
        }

        let mut ext_crates: BTreeSet<String> = BTreeSet::new();
        for m in &cluster.members {
            if m.role.is_dependency() {
                continue;
            }
            if let Some(src) = sources.get(&(m.repo.clone(), m.path.clone())) {
                ext_crates.extend(extract_external_crate_refs(src, m));
            }
        }

        let consumers_vec: Vec<UnitId> = consumers.iter().cloned().collect();
        let deps_vec: Vec<UnitId> = matched_deps.iter().cloned().collect();
        let Some(placement) =
            graph.recommend_unit_placement(&consumers_vec, &deps_vec, &ext_crates)
        else {
            continue;
        };

        let key = match &placement {
            UnitPlacementRecommendation::ReuseExistingDependency { dep, .. } => {
                BundleGroupKey::ReuseDep {
                    dep: dep.clone(),
                    consumers: consumers_vec.clone(),
                }
            }
            UnitPlacementRecommendation::ExtractToExistingUnit { target, .. } => {
                BundleGroupKey::ExtractExisting {
                    target: target.clone(),
                }
            }
            UnitPlacementRecommendation::SynthesizeNewSharedLib {
                consumers,
                minimal_external_deps,
                ..
            } => BundleGroupKey::SynthesizeNew {
                consumers: consumers.clone(),
                ext_dep_names: minimal_external_deps
                    .iter()
                    .map(|d| d.name.clone())
                    .collect(),
            },
        };

        let acc = groups.entry(key).or_default();
        acc.consumers.extend(consumers);
        acc.matched_deps.extend(matched_deps);
        acc.ext_crates.extend(ext_crates);
        acc.seam_cluster_ids.insert(cluster.id.clone());
        for m in &cluster.members {
            if m.role.is_first_party() {
                acc.symbols.insert(m.symbol.clone());
            }
        }
        acc.total_duplicated_lines += cluster.duplicated_lines;
        acc.total_roi_score += cluster.roi_score;
    }

    // Attach co-referenced / same-consumer structural type clusters to matching bundles.
    for tc in &report.structural_type_clusters {
        let mut tc_consumers: BTreeSet<UnitId> = BTreeSet::new();
        let mut tc_deps: BTreeSet<UnitId> = BTreeSet::new();
        for m in &tc.members {
            if let Some(node) = graph.unit_for_file(&m.repo, &m.path) {
                if m.role.is_dependency() || node.role.is_dependency() {
                    tc_deps.insert(node.id.clone());
                } else {
                    tc_consumers.insert(node.id.clone());
                }
            }
        }
        if tc_consumers.is_empty() {
            continue;
        }
        for acc in groups.values_mut() {
            let overlap_consumers = tc_consumers.intersection(&acc.consumers).count();
            let shares_dep = !tc_deps.is_disjoint(&acc.matched_deps);
            if (tc_consumers.len() >= 2 && tc_consumers.is_subset(&acc.consumers))
                || (overlap_consumers >= 1 && shares_dep)
            {
                acc.type_cluster_hashes.insert(tc.shape_blake3.clone());
            }
        }
    }

    let mut bundles: Vec<SharedLibBundle> = Vec::new();
    for (key, acc) in groups {
        let consumers: Vec<UnitId> = acc.consumers.into_iter().collect();
        let matched_deps: Vec<UnitId> = acc.matched_deps.into_iter().collect();
        let Some(placement) =
            graph.recommend_unit_placement(&consumers, &matched_deps, &acc.ext_crates)
        else {
            continue;
        };
        let minimal_external_deps = match &placement {
            UnitPlacementRecommendation::ReuseExistingDependency { .. } => Vec::new(),
            UnitPlacementRecommendation::ExtractToExistingUnit { .. } => {
                graph.resolve_external_deps(&consumers, &acc.ext_crates)
            }
            UnitPlacementRecommendation::SynthesizeNewSharedLib {
                minimal_external_deps,
                ..
            } => minimal_external_deps.clone(),
        };
        let suggested_name = match &placement {
            UnitPlacementRecommendation::ReuseExistingDependency { dep, .. } => dep.unit.clone(),
            UnitPlacementRecommendation::ExtractToExistingUnit { target, .. } => {
                target.unit.clone()
            }
            UnitPlacementRecommendation::SynthesizeNewSharedLib { suggested_name, .. } => {
                suggested_name.clone()
            }
        };
        let seam_cluster_ids: Vec<String> = acc.seam_cluster_ids.into_iter().collect();
        let type_cluster_hashes: Vec<String> = acc.type_cluster_hashes.into_iter().collect();
        let symbols: Vec<String> = acc.symbols.into_iter().collect();
        let id = bundle_id(&key, &consumers, &seam_cluster_ids, &type_cluster_hashes);
        bundles.push(SharedLibBundle {
            id,
            suggested_name,
            placement,
            consumers,
            minimal_external_deps,
            seam_cluster_ids,
            type_cluster_hashes,
            symbols,
            total_duplicated_lines: acc.total_duplicated_lines,
            total_roi_score: acc.total_roi_score,
        });
    }

    bundles.sort_by(|a, b| {
        b.total_roi_score
            .total_cmp(&a.total_roi_score)
            .then_with(|| b.total_duplicated_lines.cmp(&a.total_duplicated_lines))
            .then_with(|| a.id.cmp(&b.id))
    });
    bundles
}

fn bundle_id(
    key: &BundleGroupKey,
    consumers: &[UnitId],
    seam_ids: &[String],
    type_hashes: &[String],
) -> String {
    let mut h = blake3::Hasher::new();
    let tag = match key {
        BundleGroupKey::ReuseDep { .. } => "reuse",
        BundleGroupKey::ExtractExisting { .. } => "extract",
        BundleGroupKey::SynthesizeNew { .. } => "synthesize",
    };
    h.update(tag.as_bytes());
    h.update(&[0x1e]);
    for c in consumers {
        h.update(c.repo.as_bytes());
        h.update(&[0x1f]);
        h.update(c.unit.as_bytes());
        h.update(&[0x1e]);
    }
    for s in seam_ids {
        h.update(s.as_bytes());
        h.update(&[0x1f]);
    }
    h.update(&[0x1e]);
    for t in type_hashes {
        h.update(t.as_bytes());
        h.update(&[0x1f]);
    }
    h.finalize().to_hex().chars().take(16).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Analyzer;
    use crate::cluster::{SeamCluster, StructuralTypeCluster, TypeMemberRef};
    use crate::index::{AnalysisConfig, CrossRepoPolicy, ExactMatchKind, REPORT_SCHEMA_VERSION};
    use crate::lang::SourceLanguage;
    use crate::normalize::{TypeDeclKind, Visibility};

    fn uid(repo: &str, unit: &str) -> UnitId {
        UnitId {
            repo: repo.to_owned(),
            unit: unit.to_owned(),
        }
    }

    fn sample_cargo_metadata_json() -> &'static str {
        r#"{
          "packages": [
            {
              "name": "app-cli",
              "version": "0.1.0",
              "id": "path+file:///ws/alpha/crates/app-cli#0.1.0",
              "source": null,
              "manifest_path": "/ws/alpha/crates/app-cli/Cargo.toml",
              "dependencies": [
                { "name": "app-core", "req": "^0.1.0", "kind": null, "target": null, "rename": null },
                { "name": "serde", "req": "^1.0", "kind": null, "target": null, "rename": "my_serde" },
                { "name": "shared-macro", "req": "^0.1.0", "kind": null, "target": null, "rename": null },
                { "name": "owned-lib", "req": "*", "kind": null, "target": null, "rename": null },
                { "name": "dev-cycle", "req": "*", "kind": "dev", "target": null, "rename": null }
              ],
              "targets": [
                { "kind": ["bin"], "name": "app-cli" }
              ]
            },
            {
              "name": "app-core",
              "version": "0.1.0",
              "id": "path+file:///ws/alpha/crates/app-core#0.1.0",
              "source": null,
              "manifest_path": "/ws/alpha/crates/app-core/Cargo.toml",
              "dependencies": [
                { "name": "blake3", "req": "^1.5", "kind": null, "target": null, "rename": null },
                { "name": "app-cli", "req": "*", "kind": "dev", "target": null, "rename": null }
              ],
              "targets": [
                { "kind": ["lib"], "name": "app_core" }
              ]
            },
            {
              "name": "shared-macro",
              "version": "0.1.0",
              "id": "path+file:///ws/alpha/crates/shared-macro#0.1.0",
              "source": null,
              "manifest_path": "/ws/alpha/crates/shared-macro/Cargo.toml",
              "dependencies": [],
              "targets": [
                { "kind": ["proc-macro"], "name": "shared_macro" }
              ]
            },
            {
              "name": "owned-lib",
              "version": "0.2.0",
              "id": "git+https://github.com/OnixResearch/beta#deadbeef",
              "source": "git+https://github.com/OnixResearch/beta?branch=main#deadbeef",
              "manifest_path": "/home/u/.cargo/git/checkouts/beta-1234/deadbeef/crates/owned-lib/Cargo.toml",
              "dependencies": [],
              "targets": [
                { "kind": ["lib"], "name": "owned_lib" }
              ]
            },
            {
              "name": "serde",
              "version": "1.0.210",
              "id": "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.210",
              "source": "sparse+https://index.crates.io/",
              "manifest_path": "/home/u/.cargo/registry/src/index/serde-1.0.210/Cargo.toml",
              "dependencies": [
                { "name": "serde_derive", "req": "=1.0.210", "kind": null, "target": null, "rename": null }
              ],
              "targets": [
                { "kind": ["lib"], "name": "serde" }
              ]
            },
            {
              "name": "serde_derive",
              "version": "1.0.210",
              "id": "registry+https://github.com/rust-lang/crates.io-index#serde_derive@1.0.210",
              "source": "registry+https://github.com/rust-lang/crates.io-index",
              "manifest_path": "/home/u/.cargo/registry/src/index/serde_derive-1.0.210/Cargo.toml",
              "dependencies": [],
              "targets": [
                { "kind": ["proc-macro"], "name": "serde_derive" }
              ]
            },
            {
              "name": "blake3",
              "version": "1.5.5",
              "id": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5",
              "source": "sparse+https://index.crates.io/",
              "manifest_path": "/home/u/.cargo/registry/src/index/blake3-1.5.5/Cargo.toml",
              "dependencies": [],
              "targets": [
                { "kind": ["lib"], "name": "blake3" }
              ]
            }
          ],
          "workspace_members": [
            "path+file:///ws/alpha/crates/app-cli#0.1.0",
            "path+file:///ws/alpha/crates/app-core#0.1.0",
            "path+file:///ws/alpha/crates/shared-macro#0.1.0"
          ],
          "workspace_root": "/ws/alpha",
          "resolve": {
            "nodes": [
              {
                "id": "path+file:///ws/alpha/crates/app-cli#0.1.0",
                "features": ["default", "cli"],
                "deps": [
                  { "name": "app_core", "pkg": "path+file:///ws/alpha/crates/app-core#0.1.0", "dep_kinds": [{ "kind": null, "target": null }] },
                  { "name": "my_serde", "pkg": "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.210", "dep_kinds": [{ "kind": null, "target": null }] },
                  { "name": "shared_macro", "pkg": "path+file:///ws/alpha/crates/shared-macro#0.1.0", "dep_kinds": [{ "kind": null, "target": null }] },
                  { "name": "owned_lib", "pkg": "git+https://github.com/OnixResearch/beta#deadbeef", "dep_kinds": [{ "kind": null, "target": null }] }
                ]
              },
              {
                "id": "path+file:///ws/alpha/crates/app-core#0.1.0",
                "features": ["std"],
                "deps": [
                  { "name": "blake3", "pkg": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5", "dep_kinds": [{ "kind": null, "target": null }] },
                  { "name": "app_cli", "pkg": "path+file:///ws/alpha/crates/app-cli#0.1.0", "dep_kinds": [{ "kind": "dev", "target": null }] }
                ]
              },
              {
                "id": "path+file:///ws/alpha/crates/shared-macro#0.1.0",
                "features": [],
                "deps": []
              },
              {
                "id": "git+https://github.com/OnixResearch/beta#deadbeef",
                "features": [],
                "deps": []
              },
              {
                "id": "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.210",
                "features": ["derive", "std"],
                "deps": [
                  { "name": "serde_derive", "pkg": "registry+https://github.com/rust-lang/crates.io-index#serde_derive@1.0.210", "dep_kinds": [{ "kind": null, "target": null }] }
                ]
              },
              {
                "id": "registry+https://github.com/rust-lang/crates.io-index#serde_derive@1.0.210",
                "features": [],
                "deps": []
              },
              {
                "id": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5",
                "features": ["std"],
                "deps": []
              }
            ]
          }
        }"#
    }

    #[test]
    fn from_cargo_metadata_json_maps_workspace_owned_external_proc_macro_and_filters_dev_cycles() {
        let mut owned = BTreeMap::new();
        owned.insert("alpha".to_owned(), "/ws/alpha".to_owned());
        owned.insert("beta".to_owned(), "/ws/beta".to_owned());

        let graph =
            UnitGraph::from_cargo_metadata_json(&[("alpha", sample_cargo_metadata_json())], &owned)
                .expect("parses metadata");

        let cli = graph.get(&uid("alpha", "app-cli")).expect("app-cli");
        assert!(!cli.is_library);
        assert!(!cli.is_proc_macro);
        assert_eq!(cli.root_prefix, "crates/app-cli/");
        assert_eq!(cli.features, vec!["cli", "default"]);

        // Renamed dependency preserves both dep_key and extern_crate_name.
        let serde_edge = cli
            .direct_deps
            .iter()
            .find(|e| e.target.unit == "serde")
            .expect("serde edge");
        assert_eq!(serde_edge.dep_key, "my_serde");
        assert_eq!(serde_edge.extern_crate_name.as_deref(), Some("my_serde"));
        assert_eq!(serde_edge.version_req.as_deref(), Some("^1.0"));
        assert_eq!(serde_edge.kind, DepEdgeKind::ExternalRegistry);

        // Owned git dep maps into `beta` with monorepo subdir preserved.
        let owned_edge = cli
            .direct_deps
            .iter()
            .find(|e| e.target == uid("beta", "owned-lib"))
            .expect("owned cross-repo edge");
        assert_eq!(owned_edge.kind, DepEdgeKind::OwnedCrossRepo);
        let owned_node = graph.get(&uid("beta", "owned-lib")).expect("owned-lib");
        assert_eq!(owned_node.role, SourceRole::FirstParty);
        assert_eq!(owned_node.root_prefix, "crates/owned-lib/");

        // Proc-macro crate is marked is_proc_macro=true and is_library=false.
        let pm = graph
            .get(&uid("alpha", "shared-macro"))
            .expect("shared-macro");
        assert!(pm.is_proc_macro);
        assert!(!pm.is_library);

        // Direct vs transitive external dependency roles.
        assert_eq!(
            graph
                .get(&uid("dep:cargo:serde@1.0.210", "serde"))
                .expect("serde")
                .role,
            SourceRole::DirectDependency
        );
        assert_eq!(
            graph
                .get(&uid("dep:cargo:serde_derive@1.0.210", "serde_derive"))
                .expect("serde_derive")
                .role,
            SourceRole::TransitiveDependency
        );

        // Dev-dependency edge `app-core -> app-cli` must NOT pollute runtime reachability!
        let core_deps = graph.transitive_deps(&uid("alpha", "app-core"));
        assert!(!core_deps.contains(&uid("alpha", "app-cli")));
        assert!(core_deps.contains(&uid("dep:cargo:blake3@1.5.5", "blake3")));
        assert!(graph.would_create_cycle(&uid("alpha", "app-core"), &uid("alpha", "app-cli")));
        assert!(!graph.would_create_cycle(&uid("alpha", "app-cli"), &uid("alpha", "app-core")));

        // File ownership resolution.
        assert_eq!(
            graph
                .unit_for_file("alpha", "crates/app-core/src/lib.rs")
                .map(|n| &n.id),
            Some(&uid("alpha", "app-core"))
        );
        assert_eq!(
            graph
                .unit_for_file("dep:cargo:blake3@1.5.5", "src/lib.rs")
                .map(|n| &n.id),
            Some(&uid("dep:cargo:blake3@1.5.5", "blake3"))
        );
    }

    #[test]
    fn from_unit2nix_build_plan_json_parses_v2_plan_and_skips_stdlib_and_test_only() {
        let plan_json = r#"{
          "version": 2,
          "roots": ["ws#app"],
          "workspaceMembers": {
            "app": "ws#app",
            "core": "ws#core"
          },
          "crates": {
            "ws#app": {
              "crateName": "app",
              "version": "0.1.0",
              "source": { "type": "local", "path": "." },
              "features": ["default"],
              "dependencies": [
                { "packageId": "ws#core", "externCrateName": "core_lib" },
                { "packageId": "crates.io#serde@1.0.210", "externCrateName": "renamed_serde" },
                { "packageId": "stdlib#alloc", "externCrateName": "alloc" }
              ],
              "procMacro": false,
              "libPath": null,
              "libCrateTypes": []
            },
            "ws#core": {
              "crateName": "core",
              "version": "0.1.0",
              "source": { "type": "local", "path": "crates/core" },
              "features": ["serde"],
              "dependencies": [
                { "packageId": "crates.io#serde@1.0.210", "externCrateName": "serde" }
              ],
              "procMacro": false,
              "libPath": "src/lib.rs",
              "libCrateTypes": ["lib"]
            },
            "crates.io#serde@1.0.210": {
              "crateName": "serde",
              "version": "1.0.210",
              "source": { "type": "crates-io" },
              "features": ["std", "derive"],
              "dependencies": [
                { "packageId": "crates.io#serde_derive@1.0.210", "externCrateName": "serde_derive" }
              ],
              "procMacro": false,
              "libPath": "src/lib.rs",
              "libCrateTypes": ["lib"]
            },
            "crates.io#serde_derive@1.0.210": {
              "crateName": "serde_derive",
              "version": "1.0.210",
              "source": { "type": "crates-io" },
              "features": [],
              "dependencies": [],
              "procMacro": true,
              "libPath": "src/lib.rs",
              "libCrateTypes": ["proc-macro"]
            },
            "stdlib#alloc": {
              "crateName": "alloc",
              "version": "0.0.0",
              "source": { "type": "stdlib", "path": "alloc" },
              "features": [],
              "dependencies": [],
              "procMacro": false,
              "libPath": "src/lib.rs",
              "libCrateTypes": ["rlib"]
            },
            "crates.io#proptest@1.5.0": {
              "crateName": "proptest",
              "version": "1.5.0",
              "source": { "type": "crates-io" },
              "features": [],
              "dependencies": [],
              "testOnly": true,
              "procMacro": false,
              "libPath": "src/lib.rs",
              "libCrateTypes": ["lib"]
            }
          }
        }"#;

        let graph = UnitGraph::from_unit2nix_build_plan_json(&[("demo", plan_json)])
            .expect("parses unit2nix plan");
        let app = graph.get(&uid("demo", "app")).expect("app");
        assert_eq!(app.manifest_path, "Cargo.toml");
        assert_eq!(app.root_prefix, "");
        assert!(!app.is_library);
        assert_eq!(app.direct_deps.len(), 2); // stdlib#alloc skipped!
        let serde_edge = app
            .direct_deps
            .iter()
            .find(|e| e.target.unit == "serde")
            .expect("serde edge");
        assert_eq!(
            serde_edge.extern_crate_name.as_deref(),
            Some("renamed_serde")
        );

        let core = graph.get(&uid("demo", "core")).expect("core");
        assert_eq!(core.root_prefix, "crates/core/");
        assert!(core.is_library);

        let sd = graph
            .get(&uid("dep:cargo:serde_derive@1.0.210", "serde_derive"))
            .expect("serde_derive");
        assert!(sd.is_proc_macro);
        assert!(!sd.is_library);
        assert_eq!(sd.role, SourceRole::TransitiveDependency);

        // testOnly and stdlib crates must be absent.
        assert!(
            graph
                .get(&uid("dep:cargo:proptest@1.5.0", "proptest"))
                .is_none()
        );
        assert!(graph.get(&uid("dep:cargo:alloc@0.0.0", "alloc")).is_none());
    }

    #[test]
    fn recommend_unit_placement_covers_reuse_extract_and_synthesize() {
        let mut owned = BTreeMap::new();
        owned.insert("alpha".to_owned(), "/ws/alpha".to_owned());
        owned.insert("beta".to_owned(), "/ws/beta".to_owned());
        let mut graph =
            UnitGraph::from_cargo_metadata_json(&[("alpha", sample_cargo_metadata_json())], &owned)
                .expect("parses metadata");

        // Add an unrelated second repo `gamma` with a library `gamma-lib` using `blake3`.
        let gamma_meta = r#"{
          "packages": [
            {
              "name": "gamma-lib",
              "version": "0.1.0",
              "id": "path+file:///ws/gamma#0.1.0",
              "source": null,
              "manifest_path": "/ws/gamma/Cargo.toml",
              "dependencies": [
                { "name": "blake3", "req": "^1.5", "kind": null, "target": null, "rename": null }
              ],
              "targets": [{ "kind": ["lib"], "name": "gamma_lib" }]
            },
            {
              "name": "blake3",
              "version": "1.5.5",
              "id": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5",
              "source": "sparse+https://index.crates.io/",
              "manifest_path": "/home/u/.cargo/registry/src/index/blake3-1.5.5/Cargo.toml",
              "dependencies": [],
              "targets": [{ "kind": ["lib"], "name": "blake3" }]
            }
          ],
          "workspace_members": ["path+file:///ws/gamma#0.1.0"],
          "workspace_root": "/ws/gamma",
          "resolve": {
            "nodes": [
              {
                "id": "path+file:///ws/gamma#0.1.0",
                "features": [],
                "deps": [
                  { "name": "blake3", "pkg": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5", "dep_kinds": [{ "kind": null, "target": null }] }
                ]
              },
              {
                "id": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5",
                "features": [],
                "deps": []
              }
            ]
          }
        }"#;
        owned.insert("gamma".to_owned(), "/ws/gamma".to_owned());
        let gamma_graph =
            UnitGraph::from_cargo_metadata_json(&[("gamma", gamma_meta)], &owned).expect("gamma");
        graph.merge(gamma_graph);

        // 1. ReuseExistingDependency: app-core already directly depends on blake3, app-cli does not.
        let reuse = graph.recommend_unit_placement(
            &[uid("alpha", "app-cli"), uid("alpha", "app-core")],
            &[uid("dep:cargo:blake3@1.5.5", "blake3")],
            &BTreeSet::new(),
        );
        assert_eq!(
            reuse,
            Some(UnitPlacementRecommendation::ReuseExistingDependency {
                dep: uid("dep:cargo:blake3@1.5.5", "blake3"),
                dep_version: Some("1.5.5".to_owned()),
                already_direct_in: vec![uid("alpha", "app-core")],
                needs_dep_in: vec![uid("alpha", "app-cli")],
            })
        );

        // 2. ExtractToExistingUnit: app-cli and app-core -> extracts to app-core (app-cli already depends on it),
        //    and detects that `my_serde` (renamed `serde`) must be added to `app-core`.
        let extract = graph.recommend_unit_placement(
            &[uid("alpha", "app-cli"), uid("alpha", "app-core")],
            &[],
            &BTreeSet::from(["my_serde".to_owned(), "blake3".to_owned()]),
        );
        assert_eq!(
            extract,
            Some(UnitPlacementRecommendation::ExtractToExistingUnit {
                target: uid("alpha", "app-core"),
                units_needing_dep: vec![],
                external_deps_to_add: vec![ResolvedExternalDep {
                    name: "serde".to_owned(),
                    version_req: "^1.0".to_owned(),
                }],
            })
        );

        // 3. SynthesizeNewSharedLib: unrelated repos `alpha/app-core` and `gamma/gamma-lib`
        //    with `blake3` external dep footprint.
        let synth = graph.recommend_unit_placement(
            &[uid("alpha", "app-core"), uid("gamma", "gamma-lib")],
            &[],
            &BTreeSet::from(["blake3".to_owned()]),
        );
        match synth {
            Some(UnitPlacementRecommendation::SynthesizeNewSharedLib {
                suggested_name,
                consumers,
                minimal_external_deps,
                reason,
            }) => {
                assert_eq!(suggested_name, "alpha-gamma-shared");
                assert_eq!(
                    consumers,
                    vec![uid("alpha", "app-core"), uid("gamma", "gamma-lib")]
                );
                assert_eq!(
                    minimal_external_deps,
                    vec![ResolvedExternalDep {
                        name: "blake3".to_owned(),
                        version_req: "^1.5".to_owned(),
                    }]
                );
                assert!(reason.contains("independent repositories"), "{reason}");
            }
            other => panic!("expected SynthesizeNewSharedLib, got {other:?}"),
        }

        // 4. Proc-macro + binary in same repo cannot extract to proc-macro -> SynthesizeNewSharedLib.
        let pm_synth = graph.recommend_unit_placement(
            &[uid("alpha", "app-cli"), uid("alpha", "shared-macro")],
            &[],
            &BTreeSet::new(),
        );
        assert!(matches!(
            pm_synth,
            Some(UnitPlacementRecommendation::SynthesizeNewSharedLib { .. })
        ));
    }

    #[test]
    fn extract_external_crate_refs_finds_imported_and_qualified_external_crates_only() {
        let src = r#"
use std::collections::BTreeMap;
use core::fmt::Display;
use blake3::Hasher;
use crate::internal::Helper;

mod local_mod {
    pub fn x() {}
}

pub fn hash_json(data: &[u8]) -> String {
    let mut h = Hasher::new();
    h.update(data);
    local_mod::x();
    serde_json::to_string(&h.finalize().to_hex().to_string()).unwrap_or_default()
}

pub fn pure_math(a: u64, b: u64) -> u64 {
    let _map: BTreeMap<u64, u64> = BTreeMap::new();
    a.wrapping_add(b)
}
"#;
        let hash_unit = CodeUnitRef {
            repo: "r".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: UnitKind::Function,
            symbol: "hash_json".to_owned(),
            start_line: 11,
            end_line: 16,
            line_count: 6,
            token_count: 30,
            blake3: String::new(),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role: SourceRole::FirstParty,
            visibility: Visibility::Public,
            package_name: None,
        };
        let refs = extract_external_crate_refs(src, &hash_unit);
        assert_eq!(
            refs,
            BTreeSet::from(["blake3".to_owned(), "serde_json".to_owned()])
        );

        let pure_unit = CodeUnitRef {
            symbol: "pure_math".to_owned(),
            start_line: 18,
            end_line: 21,
            ..hash_unit
        };
        assert!(extract_external_crate_refs(src, &pure_unit).is_empty());
    }

    #[test]
    fn plan_shared_lib_bundles_groups_by_consumers_and_dep_footprint_with_type_clusters() {
        let src_a = r#"
use blake3::Hasher;

pub struct DigestEntry {
    pub label: String,
    pub digest: String,
}

pub fn compute_digest_a(input: &[u8], tag: &str) -> String {
    let mut h = Hasher::new();
    h.update(tag.as_bytes());
    h.update(input);
    let hex = h.finalize().to_hex().to_string();
    format!("{tag}:{hex}")
}

pub fn pure_fold_a(xs: &[u64], init: u64) -> u64 {
    let mut acc = init;
    for x in xs {
        acc = acc.wrapping_mul(31).wrapping_add(*x);
    }
    acc
}
"#;
        let src_b = r#"
use blake3::Hasher;

pub struct HashRecord {
    pub label: String,
    pub digest: String,
}

pub fn compute_digest_b(bytes: &[u8], prefix: &str) -> String {
    let mut hasher = Hasher::new();
    hasher.update(prefix.as_bytes());
    hasher.update(bytes);
    let out = hasher.finalize().to_hex().to_string();
    format!("{prefix}:{out}")
}

pub fn pure_fold_b(values: &[u64], seed: u64) -> u64 {
    let mut total = seed;
    for v in values {
        total = total.wrapping_mul(31).wrapping_add(*v);
    }
    total
}
"#;
        let cfg = AnalysisConfig {
            min_fn_tokens: 15,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 4,
            ..Default::default()
        };
        let mut analyzer = Analyzer::new(cfg);
        analyzer.ingest_source("repo-a", "src/lib.rs", src_a);
        analyzer.ingest_source("repo-b", "src/lib.rs", src_b);
        let report = analyzer.finish();
        assert_eq!(report.clusters.len(), 2);
        assert_eq!(report.structural_type_clusters.len(), 1);

        let meta_a = r#"{
          "packages": [
            {
              "name": "lib-a", "version": "0.1.0", "id": "path+file:///ws/repo-a#0.1.0",
              "source": null, "manifest_path": "/ws/repo-a/Cargo.toml",
              "dependencies": [{ "name": "blake3", "req": "^1.5", "kind": null, "target": null, "rename": null }],
              "targets": [{ "kind": ["lib"], "name": "lib_a" }]
            },
            {
              "name": "blake3", "version": "1.5.5", "id": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5",
              "source": "sparse+https://index.crates.io/",
              "manifest_path": "/cargo/blake3-1.5.5/Cargo.toml",
              "dependencies": [], "targets": [{ "kind": ["lib"], "name": "blake3" }]
            }
          ],
          "workspace_members": ["path+file:///ws/repo-a#0.1.0"],
          "workspace_root": "/ws/repo-a",
          "resolve": {
            "nodes": [
              { "id": "path+file:///ws/repo-a#0.1.0", "features": [], "deps": [{ "name": "blake3", "pkg": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5", "dep_kinds": [{ "kind": null, "target": null }] }] },
              { "id": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5", "features": [], "deps": [] }
            ]
          }
        }"#;
        let meta_b = r#"{
          "packages": [
            {
              "name": "lib-b", "version": "0.1.0", "id": "path+file:///ws/repo-b#0.1.0",
              "source": null, "manifest_path": "/ws/repo-b/Cargo.toml",
              "dependencies": [{ "name": "blake3", "req": "^1.5", "kind": null, "target": null, "rename": null }],
              "targets": [{ "kind": ["lib"], "name": "lib_b" }]
            },
            {
              "name": "blake3", "version": "1.5.5", "id": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5",
              "source": "sparse+https://index.crates.io/",
              "manifest_path": "/cargo/blake3-1.5.5/Cargo.toml",
              "dependencies": [], "targets": [{ "kind": ["lib"], "name": "blake3" }]
            }
          ],
          "workspace_members": ["path+file:///ws/repo-b#0.1.0"],
          "workspace_root": "/ws/repo-b",
          "resolve": {
            "nodes": [
              { "id": "path+file:///ws/repo-b#0.1.0", "features": [], "deps": [{ "name": "blake3", "pkg": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5", "dep_kinds": [{ "kind": null, "target": null }] }] },
              { "id": "registry+https://github.com/rust-lang/crates.io-index#blake3@1.5.5", "features": [], "deps": [] }
            ]
          }
        }"#;
        let graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", meta_a), ("repo-b", meta_b)],
            &BTreeMap::new(),
        )
        .expect("graph builds");

        let mut sources = BTreeMap::new();
        sources.insert(
            ("repo-a".to_owned(), "src/lib.rs".to_owned()),
            src_a.to_owned(),
        );
        sources.insert(
            ("repo-b".to_owned(), "src/lib.rs".to_owned()),
            src_b.to_owned(),
        );

        let bundles = plan_shared_lib_bundles(&report, &sources, &graph);
        // Two distinct external dep footprints (`blake3` vs zero-dep pure) produce two bundles!
        assert_eq!(bundles.len(), 2, "{bundles:#?}");
        let blake_bundle = bundles
            .iter()
            .find(|b| b.minimal_external_deps.iter().any(|d| d.name == "blake3"))
            .expect("blake3 bundle");
        let pure_bundle = bundles
            .iter()
            .find(|b| b.minimal_external_deps.is_empty())
            .expect("pure bundle");
        assert_eq!(blake_bundle.id.len(), 16);
        assert_eq!(
            blake_bundle.consumers,
            vec![uid("repo-a", "lib-a"), uid("repo-b", "lib-b")]
        );
        assert_eq!(blake_bundle.type_cluster_hashes.len(), 1);
        assert!(blake_bundle.symbols.iter().any(|s| s == "compute_digest_a"));
        assert!(pure_bundle.symbols.iter().any(|s| s == "pure_fold_a"));

        // Verify deterministic ordering and schema round-trip.
        let json = serde_json::to_string(&bundles).expect("serializes");
        let back: Vec<SharedLibBundle> = serde_json::from_str(&json).expect("deserializes");
        assert_eq!(bundles, back);

        // Smoke-check `from_workspace_graph` and `CrossRepoPolicy`/`AnalysisReport` compatibility.
        let ws = WorkspaceGraph::from_manifests(&BTreeMap::from([
            (
                ("mono".to_owned(), "a/Cargo.toml".to_owned()),
                "[package]\nname = \"a\"\n[dependencies]\ncore = { path = \"../core\" }\n"
                    .to_owned(),
            ),
            (
                ("mono".to_owned(), "b/Cargo.toml".to_owned()),
                "[package]\nname = \"b\"\n[dependencies]\ncore = { path = \"../core\" }\n"
                    .to_owned(),
            ),
            (
                ("mono".to_owned(), "core/Cargo.toml".to_owned()),
                "[package]\nname = \"core\"\n".to_owned(),
            ),
        ]));
        let ws_graph = UnitGraph::from_workspace_graph(&ws);
        let synthetic_report = AnalysisReport {
            schema_version: REPORT_SCHEMA_VERSION,
            files_indexed: 2,
            files_skipped_parse_error: 0,
            units_indexed: 2,
            matches: Vec::new(),
            repeated_types: Vec::new(),
            clusters: vec![SeamCluster {
                id: "1111222233334444".to_owned(),
                kind: UnitKind::Function,
                exact_kind: ExactMatchKind::ExactNormalizedAst,
                member_count: 2,
                repo_count: 1,
                crate_count: 2,
                avg_lines: 20,
                duplicated_lines: 20,
                min_jaccard: 1.0,
                avg_jaccard: 1.0,
                roi_score: 30.0,
                members: vec![
                    CodeUnitRef {
                        repo: "mono".to_owned(),
                        path: "a/src/lib.rs".to_owned(),
                        kind: UnitKind::Function,
                        symbol: "f".to_owned(),
                        start_line: 1,
                        end_line: 20,
                        line_count: 20,
                        token_count: 50,
                        blake3: String::new(),
                        strict_blake3: String::new(),
                        literal_blake3: String::new(),
                        is_test: false,
                        role: SourceRole::FirstParty,
                        visibility: Visibility::Public,
                        package_name: None,
                    },
                    CodeUnitRef {
                        repo: "mono".to_owned(),
                        path: "b/src/lib.rs".to_owned(),
                        kind: UnitKind::Function,
                        symbol: "g".to_owned(),
                        start_line: 1,
                        end_line: 20,
                        line_count: 20,
                        token_count: 50,
                        blake3: String::new(),
                        strict_blake3: String::new(),
                        literal_blake3: String::new(),
                        is_test: false,
                        role: SourceRole::FirstParty,
                        visibility: Visibility::Public,
                        package_name: None,
                    },
                ],
                category: SeamCategory::Logic,
            }],
            structural_type_clusters: vec![StructuralTypeCluster {
                shape_blake3: "deadbeef".to_owned(),
                kind: TypeDeclKind::Struct,
                canonical_signature: "struct { u64, String }".to_owned(),
                member_count: 2,
                repo_count: 1,
                members: vec![
                    TypeMemberRef {
                        repo: "mono".to_owned(),
                        path: "a/src/lib.rs".to_owned(),
                        name: "ItemA".to_owned(),
                        line: 1,
                        serde_attrs: Vec::new(),
                        role: SourceRole::FirstParty,
                    },
                    TypeMemberRef {
                        repo: "mono".to_owned(),
                        path: "b/src/lib.rs".to_owned(),
                        name: "ItemB".to_owned(),
                        line: 1,
                        serde_attrs: Vec::new(),
                        role: SourceRole::FirstParty,
                    },
                ],
                language: Some(SourceLanguage::Rust),
            }],
        };
        let ws_bundles = ws_graph.plan_shared_lib_bundles(&synthetic_report, &BTreeMap::new());
        assert_eq!(ws_bundles.len(), 1);
        assert_eq!(
            ws_bundles[0].placement,
            UnitPlacementRecommendation::ExtractToExistingUnit {
                target: uid("mono", "core"),
                units_needing_dep: vec![],
                external_deps_to_add: vec![],
            }
        );
        assert_eq!(ws_bundles[0].type_cluster_hashes, vec!["deadbeef"]);
        let _ = CrossRepoPolicy::IncludeSameRepo;
    }

    #[test]
    fn unit2nix_classifies_cdylib_as_non_lib_and_out_of_tree_local_as_external_dep() {
        let plan_json = r#"{
            "version": 2,
            "workspaceMembers": {
                "app": "path+file:///ws/app#app@0.1.0",
                "ffi": "path+file:///ws/ffi#ffi@0.1.0"
            },
            "crates": {
                "path+file:///ws/app#app@0.1.0": {
                    "crateName": "app",
                    "version": "0.1.0",
                    "source": { "type": "local", "path": "app" },
                    "dependencies": [
                        { "packageId": "path+file:///external/ext-abs#ext-abs@0.2.0", "externCrateName": "ext_abs" },
                        { "packageId": "path+file:///sibling/ext-rel#ext-rel@0.3.0", "externCrateName": "ext_rel" }
                    ],
                    "libPath": "src/lib.rs",
                    "libCrateTypes": ["rlib"]
                },
                "path+file:///ws/ffi#ffi@0.1.0": {
                    "crateName": "ffi",
                    "version": "0.1.0",
                    "source": { "type": "local", "path": "ffi" },
                    "dependencies": [],
                    "libPath": "src/lib.rs",
                    "libCrateTypes": ["cdylib", "staticlib"]
                },
                "path+file:///external/ext-abs#ext-abs@0.2.0": {
                    "crateName": "ext-abs",
                    "version": "0.2.0",
                    "source": { "type": "local", "path": "/external/ext-abs" },
                    "dependencies": [],
                    "libPath": "src/lib.rs",
                    "libCrateTypes": ["lib"]
                },
                "path+file:///sibling/ext-rel#ext-rel@0.3.0": {
                    "crateName": "ext-rel",
                    "version": "0.3.0",
                    "source": { "type": "local", "path": "../sibling/ext-rel" },
                    "dependencies": [],
                    "libPath": "src/lib.rs",
                    "libCrateTypes": ["lib"]
                }
            }
        }"#;

        let graph = UnitGraph::from_unit2nix_build_plan_json(&[("myrepo", plan_json)]).unwrap();
        let app = graph.get(&uid("myrepo", "app")).expect("app");
        assert!(app.is_library);
        let ffi = graph.get(&uid("myrepo", "ffi")).expect("ffi");
        assert!(
            !ffi.is_library,
            "cdylib/staticlib-only crate must not be classified as a Rust library"
        );
        assert!(
            graph.get(&uid("myrepo", "ext-abs")).is_none(),
            "absolute out-of-tree local path must not be owned by myrepo"
        );
        assert!(
            graph.get(&uid("myrepo", "ext-rel")).is_none(),
            "..-escaping out-of-tree local path must not be owned by myrepo"
        );
        let ext_abs = graph
            .get(&uid("dep:cargo:ext-abs@0.2.0", "ext-abs"))
            .expect("ext-abs external dep");
        assert_eq!(ext_abs.role, SourceRole::DirectDependency);
        assert!(ext_abs.root_prefix.is_empty());
        let ext_rel = graph
            .get(&uid("dep:cargo:ext-rel@0.3.0", "ext-rel"))
            .expect("ext-rel external dep");
        assert_eq!(ext_rel.role, SourceRole::DirectDependency);
        assert!(ext_rel.root_prefix.is_empty());
    }

    #[test]
    fn cargo_resolve_fallback_excludes_dev_only_deps_and_avoids_substring_matches() {
        let meta_json = r#"{
            "workspace_root": "/ws",
            "workspace_members": ["app 0.1.0 (path+file:///ws/app)", "helper 0.1.0 (path+file:///ws/helper)"],
            "packages": [
                {
                    "id": "app 0.1.0 (path+file:///ws/app)",
                    "name": "app",
                    "version": "0.1.0",
                    "source": null,
                    "manifest_path": "/ws/app/Cargo.toml",
                    "targets": [{"kind": ["lib"], "name": "app"}],
                    "dependencies": [
                        {"name": "log", "req": "^0.4", "kind": null, "target": null},
                        {"name": "dialog", "req": "^0.1", "kind": "dev", "target": null}
                    ]
                },
                {
                    "id": "helper 0.1.0 (path+file:///ws/helper)",
                    "name": "helper",
                    "version": "0.1.0",
                    "source": null,
                    "manifest_path": "/ws/helper/Cargo.toml",
                    "targets": [{"kind": ["lib"], "name": "helper"}],
                    "dependencies": [
                        {"name": "app", "req": "*", "kind": "dev", "target": null}
                    ]
                },
                {
                    "id": "log 0.4.22 (registry+https://github.com/rust-lang/crates.io-index)",
                    "name": "log",
                    "version": "0.4.22",
                    "source": "registry+https://github.com/rust-lang/crates.io-index",
                    "manifest_path": "/cargo/log-0.4.22/Cargo.toml",
                    "targets": [{"kind": ["lib"], "name": "log"}],
                    "dependencies": []
                },
                {
                    "id": "dialog 0.1.0 (registry+https://github.com/rust-lang/crates.io-index)",
                    "name": "dialog",
                    "version": "0.1.0",
                    "source": "registry+https://github.com/rust-lang/crates.io-index",
                    "manifest_path": "/cargo/dialog-0.1.0/Cargo.toml",
                    "targets": [{"kind": ["lib"], "name": "dialog"}],
                    "dependencies": []
                }
            ],
            "resolve": {
                "nodes": [
                    {
                        "id": "app 0.1.0 (path+file:///ws/app)",
                        "dependencies": [
                            "log 0.4.22 (registry+https://github.com/rust-lang/crates.io-index)",
                            "dialog 0.1.0 (registry+https://github.com/rust-lang/crates.io-index)"
                        ],
                        "deps": [],
                        "features": []
                    },
                    {
                        "id": "helper 0.1.0 (path+file:///ws/helper)",
                        "dependencies": ["app 0.1.0 (path+file:///ws/app)"],
                        "deps": [],
                        "features": []
                    }
                ]
            }
        }"#;

        let graph =
            UnitGraph::from_cargo_metadata_json(&[("ws", meta_json)], &BTreeMap::new()).unwrap();
        let app = graph.get(&uid("ws", "app")).expect("app");
        let app_targets: Vec<&str> = app
            .direct_deps
            .iter()
            .map(|e| e.target.unit.as_str())
            .collect();
        assert_eq!(
            app_targets,
            vec!["log"],
            "dev dep `dialog` must not match normal dep `log` by substring"
        );
        let helper = graph.get(&uid("ws", "helper")).expect("helper");
        assert!(
            helper.direct_deps.is_empty(),
            "crate with only dev-dependencies must not leak dev-dep edges in resolve fallback: {:?}",
            helper.direct_deps
        );
    }
}
