//! Pure, zero-I/O architectural coupling & boundary intelligence.
//!
//! Provides three complementary structural detectors over in-memory source maps
//! and an optional [`UnitGraph`]:
//! 1. **Dependency-Cutting Inverse Seams ([`detect_fat_dep_edges`])**: finds
//!    first-party crates that pull in a heavy transitive dependency graph for
//!    only a handful of symbols.
//! 2. **FCIS Pure-Core Carving ([`detect_pure_core_candidates`])**: finds
//!    imperative-shell crates that mix I/O files with substantial pure
//!    computational modules suitable for extraction into a zero-I/O core crate.
//! 3. **Cross-Repo Vendor Drift ([`detect_vendor_drift`])**: detects vendored
//!    subtrees (`vendor/<name>/...` or `vendor/sources/<name>/...`) and measures
//!    BLAKE3 byte-level drift against canonical upstream repos or peer vendors.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use syn::visit::{self, Visit};

use crate::unit_graph::{UnitDepEdge, UnitGraph, UnitId};

/// `std::*` modules considered imperative-shell / I/O boundaries.
const STD_IO_MODULES: &[&str] = &["fs", "net", "process", "env", "time", "io"];

/// External crate roots considered imperative-shell / I/O boundaries.
const EXTERNAL_IO_CRATES: &[&str] = &[
    "tokio", "reqwest", "rusqlite", "git2", "hyper", "nix", "libc",
];

/// Configuration thresholds for [`run_arch_audit`] and its individual detectors.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ArchAuditConfig {
    /// Minimum transitive normal-dependency count for a dependency crate to be
    /// considered "heavy" (default: `10`).
    pub min_heavy_transitive_deps: usize,
    /// Maximum distinct symbols a consumer may reference from a heavy dependency
    /// for the edge to be flagged as a fat dependency edge (default: `3`).
    pub max_used_symbols: usize,
    /// Minimum number of pure non-test functions in pure files required to flag
    /// an imperative-shell crate for FCIS pure-core carving (default: `5`).
    pub min_pure_fns: usize,
    /// Minimum total lines of code across pure files required to flag an
    /// imperative-shell crate for FCIS pure-core carving (default: `120`).
    pub min_pure_lines: usize,
}

impl Default for ArchAuditConfig {
    fn default() -> Self {
        Self {
            min_heavy_transitive_deps: 10,
            max_used_symbols: 3,
            min_pure_fns: 5,
            min_pure_lines: 120,
        }
    }
}

/// A first-party crate pulling in a heavy dependency for only a few symbols.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FatDepEdgeFinding {
    pub consumer_repo: String,
    pub consumer_crate: String,
    pub heavy_dep_crate: String,
    pub heavy_dep_transitive_count: usize,
    pub used_symbols: Vec<String>,
    pub estimated_deps_saved: usize,
    pub recommendation: String,
}

/// An imperative-shell crate containing substantial pure code suitable for
/// carving into a dedicated zero-I/O core crate.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PureCoreCandidate {
    pub repo: String,
    pub crate_dir: String,
    pub io_file_count: usize,
    pub pure_file_count: usize,
    pub pure_fn_count: usize,
    pub pure_lines: usize,
    pub pure_files: Vec<String>,
    pub suggested_core_crate: String,
    pub recommendation: String,
}

/// Whether a vendored subtree matches its reference byte-for-byte or has diverged.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum VendorDriftStatus {
    Identical,
    Diverged,
}

/// Comparison of one vendored subtree against either a canonical upstream repo
/// or a peer repository vendoring the same dependency.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct VendorDriftFinding {
    pub vendor_name: String,
    pub consumer_repo: String,
    pub vendor_prefix: String,
    pub reference_repo: String,
    pub status: VendorDriftStatus,
    pub shared_files: usize,
    pub modified_files: Vec<String>,
    pub vendor_only_files: Vec<String>,
    pub upstream_only_files: Vec<String>,
    pub drift_ratio: f64,
}

/// Combined architectural coupling and boundary audit report.
#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ArchAuditReport {
    pub fat_dep_edges: Vec<FatDepEdgeFinding>,
    pub pure_core_candidates: Vec<PureCoreCandidate>,
    pub vendor_drifts: Vec<VendorDriftFinding>,
}

/// Run all architectural seam detectors over in-memory sources and an optional
/// [`UnitGraph`].
pub fn run_arch_audit(
    sources: &BTreeMap<(String, String), String>,
    unit_graph: Option<&UnitGraph>,
    config: &ArchAuditConfig,
) -> ArchAuditReport {
    let fat_dep_edges = match unit_graph {
        Some(graph) => detect_fat_dep_edges(graph, sources, config),
        None => Vec::new(),
    };
    let pure_core_candidates = detect_pure_core_candidates(sources, config);
    let vendor_drifts = detect_vendor_drift(sources);
    ArchAuditReport {
        fat_dep_edges,
        pure_core_candidates,
        vendor_drifts,
    }
}

// ---------------------------------------------------------------------------
// 1. Dependency-Cutting Inverse Seams / Fat-Edge Detector
// ---------------------------------------------------------------------------

/// Detect first-party crate edges that depend directly on a heavy dependency
/// (`transitive_dep_count >= config.min_heavy_transitive_deps`) while referencing
/// only `1..=config.max_used_symbols` distinct symbols from it.
pub fn detect_fat_dep_edges(
    unit_graph: &UnitGraph,
    sources: &BTreeMap<(String, String), String>,
    config: &ArchAuditConfig,
) -> Vec<FatDepEdgeFinding> {
    if config.max_used_symbols == 0 {
        return Vec::new();
    }

    // Precompute transitive normal dependencies for every node via deterministic BFS.
    // (`UnitNode::direct_deps` contains normal runtime dependencies only.)
    let mut transitive_map: BTreeMap<UnitId, BTreeSet<UnitId>> = BTreeMap::new();
    for node in unit_graph.nodes() {
        transitive_map.insert(node.id.clone(), bfs_transitive_deps(unit_graph, &node.id));
    }

    // Group non-test Rust source files by owning first-party UnitId.
    let mut files_by_unit: BTreeMap<UnitId, Vec<&str>> = BTreeMap::new();
    for ((repo, rel_path), source) in sources {
        if !is_runtime_rust_path(rel_path) {
            continue;
        }
        let Some(unit) = unit_graph.unit_for_file(repo, rel_path) else {
            continue;
        };
        if unit.role.is_dependency() {
            continue;
        }
        files_by_unit
            .entry(unit.id.clone())
            .or_default()
            .push(source.as_str());
    }

    let mut findings = Vec::new();

    for unit in unit_graph.nodes() {
        if unit.role.is_dependency() {
            continue;
        }

        // Identify heavy direct dependencies of this consumer unit.
        let mut heavy_edges: Vec<(&UnitDepEdge, usize, String)> = Vec::new();
        for edge in &unit.direct_deps {
            let trans_count = transitive_map.get(&edge.target).map_or(0, BTreeSet::len);
            if trans_count >= config.min_heavy_transitive_deps {
                let crate_ident = edge_crate_ident(edge);
                heavy_edges.push((edge, trans_count, crate_ident));
            }
        }
        if heavy_edges.is_empty() {
            continue;
        }

        let Some(unit_sources) = files_by_unit.get(&unit.id) else {
            continue;
        };

        let target_idents: BTreeSet<String> = heavy_edges
            .iter()
            .map(|(_, _, ident)| ident.clone())
            .collect();

        // Parse each consumer file once and collect symbols for all heavy dep idents.
        let mut symbols_by_ident: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for src in unit_sources {
            let Ok(parsed) = syn::parse_file(src) else {
                continue;
            };
            let mut collector = CrateSymbolCollector::new(&target_idents);
            collector.visit_file(&parsed);
            for (ident, syms) in collector.symbols {
                symbols_by_ident.entry(ident).or_default().extend(syms);
            }
        }

        for (edge, heavy_dep_transitive_count, crate_ident) in heavy_edges {
            let Some(syms) = symbols_by_ident.get(&crate_ident) else {
                continue;
            };
            if syms.is_empty() || syms.len() > config.max_used_symbols {
                continue;
            }

            let used_symbols: Vec<String> = syms.iter().cloned().collect();
            let estimated_deps_saved =
                estimate_deps_saved(&unit.direct_deps, &edge.target, &transitive_map);
            let sym_list = used_symbols.join(", ");
            let recommendation = format!(
                "Crate `{}` pulls in `{}` ({} transitive deps, ~{} exclusive) for only {} symbol(s) ({}); extract those symbols into a `#![no_std]` leaf crate and sever the heavy edge.",
                unit.id.unit,
                edge.target.unit,
                heavy_dep_transitive_count,
                estimated_deps_saved,
                used_symbols.len(),
                sym_list,
            );

            findings.push(FatDepEdgeFinding {
                consumer_repo: unit.id.repo.clone(),
                consumer_crate: unit.id.unit.clone(),
                heavy_dep_crate: edge.target.unit.clone(),
                heavy_dep_transitive_count,
                used_symbols,
                estimated_deps_saved,
                recommendation,
            });
        }
    }

    findings.sort_by(|a, b| {
        b.heavy_dep_transitive_count
            .cmp(&a.heavy_dep_transitive_count)
            .then_with(|| a.used_symbols.len().cmp(&b.used_symbols.len()))
            .then_with(|| a.consumer_repo.cmp(&b.consumer_repo))
            .then_with(|| a.consumer_crate.cmp(&b.consumer_crate))
            .then_with(|| a.heavy_dep_crate.cmp(&b.heavy_dep_crate))
    });

    findings
}

fn bfs_transitive_deps(unit_graph: &UnitGraph, start: &UnitId) -> BTreeSet<UnitId> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    queue.push_back(start.clone());
    while let Some(curr) = queue.pop_front() {
        let Some(node) = unit_graph.get(&curr) else {
            continue;
        };
        for edge in &node.direct_deps {
            if visited.insert(edge.target.clone()) {
                queue.push_back(edge.target.clone());
            }
        }
    }
    visited
}

fn estimate_deps_saved(
    direct_deps: &[UnitDepEdge],
    heavy_target: &UnitId,
    transitive_map: &BTreeMap<UnitId, BTreeSet<UnitId>>,
) -> usize {
    let mut heavy_footprint: BTreeSet<&UnitId> = BTreeSet::new();
    heavy_footprint.insert(heavy_target);
    if let Some(deps) = transitive_map.get(heavy_target) {
        heavy_footprint.extend(deps.iter());
    }

    let mut other_reachable: BTreeSet<&UnitId> = BTreeSet::new();
    for edge in direct_deps {
        if &edge.target == heavy_target {
            continue;
        }
        other_reachable.insert(&edge.target);
        if let Some(deps) = transitive_map.get(&edge.target) {
            other_reachable.extend(deps.iter());
        }
    }

    heavy_footprint.difference(&other_reachable).count()
}

fn edge_crate_ident(edge: &UnitDepEdge) -> String {
    if let Some(name) = &edge.extern_crate_name
        && !name.is_empty()
    {
        return name.clone();
    }
    if !edge.dep_key.is_empty() {
        return edge.dep_key.replace('-', "_");
    }
    edge.target.unit.replace('-', "_")
}

struct CrateSymbolCollector<'a> {
    targets: &'a BTreeSet<String>,
    symbols: BTreeMap<String, BTreeSet<String>>,
}

impl<'a> CrateSymbolCollector<'a> {
    fn new(targets: &'a BTreeSet<String>) -> Self {
        Self {
            targets,
            symbols: BTreeMap::new(),
        }
    }

    fn record(&mut self, crate_ident: &str, symbol: String) {
        if !symbol.is_empty() {
            self.symbols
                .entry(crate_ident.to_owned())
                .or_default()
                .insert(symbol);
        }
    }

    fn collect_use_tree(&mut self, tree: &syn::UseTree, prefix: &mut Vec<String>) {
        match tree {
            syn::UseTree::Path(p) => {
                prefix.push(p.ident.to_string());
                self.collect_use_tree(&p.tree, prefix);
                prefix.pop();
            }
            syn::UseTree::Name(n) => {
                let leaf = n.ident.to_string();
                if let Some(first) = prefix.first()
                    && self.targets.contains(first.as_str())
                {
                    let mut rest: Vec<&str> = prefix[1..].iter().map(String::as_str).collect();
                    if leaf != "self" {
                        rest.push(leaf.as_str());
                    }
                    if !rest.is_empty() {
                        self.record(first, rest.join("::"));
                    }
                }
            }
            syn::UseTree::Rename(r) => {
                let orig = r.ident.to_string();
                if let Some(first) = prefix.first()
                    && self.targets.contains(first.as_str())
                {
                    let mut rest: Vec<&str> = prefix[1..].iter().map(String::as_str).collect();
                    if orig != "self" {
                        rest.push(orig.as_str());
                    }
                    if !rest.is_empty() {
                        self.record(first, rest.join("::"));
                    }
                }
            }
            syn::UseTree::Glob(_) => {
                if let Some(first) = prefix.first()
                    && self.targets.contains(first.as_str())
                {
                    let mut rest: Vec<&str> = prefix[1..].iter().map(String::as_str).collect();
                    rest.push("*");
                    self.record(first, rest.join("::"));
                }
            }
            syn::UseTree::Group(g) => {
                for item in &g.items {
                    self.collect_use_tree(item, prefix);
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for CrateSymbolCollector<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if item_has_cfg_test(item) {
            return;
        }
        visit::visit_item(self, item);
    }

    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let mut prefix = Vec::new();
        self.collect_use_tree(&node.tree, &mut prefix);
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        if path.segments.len() >= 2
            && let Some(first) = path.segments.first()
        {
            let first_ident = first.ident.to_string();
            if self.targets.contains(&first_ident) {
                let rest: Vec<String> = path
                    .segments
                    .iter()
                    .skip(1)
                    .map(|seg| seg.ident.to_string())
                    .collect();
                if !rest.is_empty() {
                    self.record(&first_ident, rest.join("::"));
                }
            }
        }
        visit::visit_path(self, path);
    }
}

// ---------------------------------------------------------------------------
// 2. FCIS Pure-Core Carving Detector
// ---------------------------------------------------------------------------

/// Detect imperative-shell Rust crates that mix I/O files with substantial pure
/// computational modules (`>= config.min_pure_fns` and `>= config.min_pure_lines`).
pub fn detect_pure_core_candidates(
    sources: &BTreeMap<(String, String), String>,
    config: &ArchAuditConfig,
) -> Vec<PureCoreCandidate> {
    struct CrateStats {
        io_file_count: usize,
        pure_files: Vec<String>,
        pure_fn_count: usize,
        pure_lines: usize,
    }

    let mut crates: BTreeMap<(String, String), CrateStats> = BTreeMap::new();

    for ((repo, rel_path), source) in sources {
        if !is_runtime_rust_path(rel_path) {
            continue;
        }
        if parse_vendor_path(rel_path).is_some() {
            continue;
        }
        let Ok(parsed) = syn::parse_file(source) else {
            continue;
        };

        let crate_dir = infer_crate_dir(rel_path);
        let mut analyzer = FilePurityVisitor::default();
        analyzer.visit_file(&parsed);

        let stats = crates
            .entry((repo.clone(), crate_dir))
            .or_insert_with(|| CrateStats {
                io_file_count: 0,
                pure_files: Vec::new(),
                pure_fn_count: 0,
                pure_lines: 0,
            });

        if analyzer.has_io {
            stats.io_file_count += 1;
        } else {
            stats.pure_files.push(rel_path.clone());
            stats.pure_fn_count += analyzer.fn_count;
            stats.pure_lines += source.lines().count();
        }
    }

    let mut candidates = Vec::new();
    for ((repo, crate_dir), mut stats) in crates {
        if stats.io_file_count == 0 {
            continue;
        }
        if stats.pure_files.is_empty()
            || stats.pure_fn_count < config.min_pure_fns
            || stats.pure_lines < config.min_pure_lines
        {
            continue;
        }
        stats.pure_files.sort();
        let pure_file_count = stats.pure_files.len();
        let suggested_core_crate = suggest_core_crate_name(&repo, &crate_dir);
        let recommendation = format!(
            "Crate `{}` in `{}` mixes {} I/O file(s) with {} pure file(s) ({} pure fns, {} lines); carve the pure modules into `{}` to enforce a Functional Core, Imperative Shell boundary.",
            crate_dir,
            repo,
            stats.io_file_count,
            pure_file_count,
            stats.pure_fn_count,
            stats.pure_lines,
            suggested_core_crate,
        );

        candidates.push(PureCoreCandidate {
            repo,
            crate_dir,
            io_file_count: stats.io_file_count,
            pure_file_count,
            pure_fn_count: stats.pure_fn_count,
            pure_lines: stats.pure_lines,
            pure_files: stats.pure_files,
            suggested_core_crate,
            recommendation,
        });
    }

    candidates.sort_by(|a, b| {
        b.pure_lines
            .cmp(&a.pure_lines)
            .then_with(|| a.repo.cmp(&b.repo))
            .then_with(|| a.crate_dir.cmp(&b.crate_dir))
    });

    candidates
}

#[derive(Default)]
struct FilePurityVisitor {
    has_io: bool,
    fn_count: usize,
}

impl FilePurityVisitor {
    fn check_segments(&mut self, first: &str, second: Option<&str>) {
        if EXTERNAL_IO_CRATES.contains(&first) {
            self.has_io = true;
            return;
        }
        if first == "std"
            && let Some(sub) = second
            && STD_IO_MODULES.contains(&sub)
        {
            self.has_io = true;
        }
    }

    fn inspect_use_tree(&mut self, tree: &syn::UseTree, prefix: &mut Vec<String>) {
        if self.has_io {
            return;
        }
        match tree {
            syn::UseTree::Path(p) => {
                prefix.push(p.ident.to_string());
                self.check_prefix(prefix);
                self.inspect_use_tree(&p.tree, prefix);
                prefix.pop();
            }
            syn::UseTree::Name(n) => {
                prefix.push(n.ident.to_string());
                self.check_prefix(prefix);
                prefix.pop();
            }
            syn::UseTree::Rename(r) => {
                prefix.push(r.ident.to_string());
                self.check_prefix(prefix);
                prefix.pop();
            }
            syn::UseTree::Glob(_) => {
                self.check_prefix(prefix);
            }
            syn::UseTree::Group(g) => {
                for item in &g.items {
                    self.inspect_use_tree(item, prefix);
                }
            }
        }
    }

    fn check_prefix(&mut self, prefix: &[String]) {
        if let Some(first) = prefix.first() {
            let second = prefix.get(1).map(String::as_str);
            self.check_segments(first.as_str(), second);
        }
    }
}

impl<'ast> Visit<'ast> for FilePurityVisitor {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if item_has_cfg_test(item) {
            return;
        }
        visit::visit_item(self, item);
    }

    fn visit_item_extern_crate(&mut self, node: &'ast syn::ItemExternCrate) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let ident = node.ident.to_string();
        self.check_segments(&ident, None);
    }

    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let mut prefix = Vec::new();
        self.inspect_use_tree(&node.tree, &mut prefix);
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.fn_count += 1;
        visit::visit_item_fn(self, node);
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.fn_count += 1;
        visit::visit_impl_item_fn(self, node);
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        if node.default.is_some() {
            self.fn_count += 1;
        }
        visit::visit_trait_item_fn(self, node);
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        if !self.has_io
            && let Some(first) = path.segments.first()
        {
            let first_str = first.ident.to_string();
            let second_str = path.segments.iter().nth(1).map(|s| s.ident.to_string());
            self.check_segments(&first_str, second_str.as_deref());
        }
        visit::visit_path(self, path);
    }
}

fn infer_crate_dir(rel_path: &str) -> String {
    let normalized = rel_path.replace('\\', "/");
    if let Some((prefix, _)) = normalized.split_once("/src/") {
        if prefix.is_empty() {
            return ".".to_owned();
        }
        return prefix.to_owned();
    }
    if normalized.starts_with("src/") {
        return ".".to_owned();
    }
    match normalized.rsplit_once('/') {
        Some((parent, _)) if !parent.is_empty() => parent.to_owned(),
        _ => ".".to_owned(),
    }
}

fn suggest_core_crate_name(repo: &str, crate_dir: &str) -> String {
    let base = if crate_dir == "." || crate_dir.is_empty() {
        repo.rsplit('/').next().unwrap_or(repo)
    } else {
        crate_dir.rsplit('/').next().unwrap_or(crate_dir)
    };
    let clean = base.replace('_', "-");
    if clean.ends_with("-core") {
        format!("{clean}-pure")
    } else {
        format!("{clean}-core")
    }
}

// ---------------------------------------------------------------------------
// 3. Cross-Repo Vendor Drift Detector
// ---------------------------------------------------------------------------

type FileHashMap = BTreeMap<String, blake3::Hash>;
type VendorInstanceKey = (String, String);

/// Detect vendored subtrees (`vendor/<name>/<path>` or
/// `vendor/sources/<name>/<path>`) and measure byte-level BLAKE3 drift against
/// canonical upstream repositories or peer vendored copies.
pub fn detect_vendor_drift(
    sources: &BTreeMap<(String, String), String>,
) -> Vec<VendorDriftFinding> {
    // vendor_name -> (consumer_repo, vendor_prefix) -> (inner_path -> blake3 hash)
    let mut vendored: BTreeMap<String, BTreeMap<VendorInstanceKey, FileHashMap>> = BTreeMap::new();
    // repo -> (rel_path -> blake3 hash) for non-vendored files
    let mut upstream_repos: BTreeMap<String, FileHashMap> = BTreeMap::new();

    for ((repo, rel_path), content) in sources {
        let hash = blake3::hash(content.as_bytes());
        if let Some((vendor_name, vendor_prefix, inner_path)) = parse_vendor_path(rel_path) {
            vendored
                .entry(vendor_name)
                .or_default()
                .entry((repo.clone(), vendor_prefix))
                .or_default()
                .insert(inner_path, hash);
        } else {
            let normalized = rel_path.replace('\\', "/");
            upstream_repos
                .entry(repo.clone())
                .or_default()
                .insert(normalized, hash);
        }
    }

    let mut findings = Vec::new();

    for (vendor_name, instances) in vendored {
        let canonical = resolve_canonical_upstream(&vendor_name, &upstream_repos);

        if let Some((ref_repo, ref_files)) = canonical {
            for ((consumer_repo, vendor_prefix), vendor_files) in &instances {
                if consumer_repo == ref_repo {
                    continue;
                }
                findings.push(compare_file_maps(
                    &vendor_name,
                    consumer_repo,
                    vendor_prefix,
                    ref_repo,
                    vendor_files,
                    ref_files,
                ));
            }
        } else if instances.len() >= 2 {
            // Pairwise drift across all repositories vendoring the same dependency.
            let entries: Vec<(&VendorInstanceKey, &FileHashMap)> = instances.iter().collect();
            for i in 0..entries.len() {
                for j in (i + 1)..entries.len() {
                    let ((ref_repo, _ref_prefix), ref_files) = entries[i];
                    let ((consumer_repo, vendor_prefix), vendor_files) = entries[j];
                    findings.push(compare_file_maps(
                        &vendor_name,
                        consumer_repo,
                        vendor_prefix,
                        ref_repo,
                        vendor_files,
                        ref_files,
                    ));
                }
            }
        }
    }

    findings.sort_by(|a, b| {
        let rank = |status: VendorDriftStatus| match status {
            VendorDriftStatus::Diverged => 0u8,
            VendorDriftStatus::Identical => 1u8,
        };
        rank(a.status)
            .cmp(&rank(b.status))
            .then_with(|| b.drift_ratio.total_cmp(&a.drift_ratio))
            .then_with(|| a.vendor_name.cmp(&b.vendor_name))
            .then_with(|| a.consumer_repo.cmp(&b.consumer_repo))
            .then_with(|| a.vendor_prefix.cmp(&b.vendor_prefix))
            .then_with(|| a.reference_repo.cmp(&b.reference_repo))
    });

    findings
}

/// Parse `vendor/sources/<name>/<inner>` or `vendor/<name>/<inner>`, returning
/// `(vendor_name, vendor_prefix, inner_path)`.
fn parse_vendor_path(rel_path: &str) -> Option<(String, String, String)> {
    let normalized = rel_path.replace('\\', "/");
    let stripped = normalized.trim_start_matches("./");

    if let Some(rest) = stripped.strip_prefix("vendor/sources/") {
        let (vendor_name, inner) = rest.split_once('/')?;
        if vendor_name.is_empty() || inner.is_empty() {
            return None;
        }
        return Some((
            vendor_name.to_owned(),
            format!("vendor/sources/{vendor_name}"),
            inner.to_owned(),
        ));
    }

    if let Some(rest) = stripped.strip_prefix("vendor/") {
        let (vendor_name, inner) = rest.split_once('/')?;
        if vendor_name.is_empty() || inner.is_empty() {
            return None;
        }
        return Some((
            vendor_name.to_owned(),
            format!("vendor/{vendor_name}"),
            inner.to_owned(),
        ));
    }

    None
}

fn resolve_canonical_upstream<'a>(
    vendor_name: &str,
    upstream_repos: &'a BTreeMap<String, BTreeMap<String, blake3::Hash>>,
) -> Option<(&'a str, &'a BTreeMap<String, blake3::Hash>)> {
    if let Some((repo, files)) = upstream_repos.get_key_value(vendor_name) {
        return Some((repo.as_str(), files));
    }
    let suffix = format!("/{vendor_name}");
    let mut matches = upstream_repos
        .iter()
        .filter(|(repo, _)| repo.ends_with(&suffix));
    let first = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some((first.0.as_str(), first.1))
}

fn compare_file_maps(
    vendor_name: &str,
    consumer_repo: &str,
    vendor_prefix: &str,
    reference_repo: &str,
    vendor_files: &BTreeMap<String, blake3::Hash>,
    ref_files: &BTreeMap<String, blake3::Hash>,
) -> VendorDriftFinding {
    let mut shared_files = 0usize;
    let mut modified_files = Vec::new();
    let mut vendor_only_files = Vec::new();
    let mut upstream_only_files = Vec::new();

    for (path, v_hash) in vendor_files {
        match ref_files.get(path) {
            Some(r_hash) => {
                shared_files += 1;
                if v_hash != r_hash {
                    modified_files.push(path.clone());
                }
            }
            None => vendor_only_files.push(path.clone()),
        }
    }

    for path in ref_files.keys() {
        if !vendor_files.contains_key(path) {
            upstream_only_files.push(path.clone());
        }
    }

    let union_total = shared_files + vendor_only_files.len() + upstream_only_files.len();
    let diff_total = modified_files.len() + vendor_only_files.len() + upstream_only_files.len();
    let status = if diff_total == 0 {
        VendorDriftStatus::Identical
    } else {
        VendorDriftStatus::Diverged
    };
    let drift_ratio = if union_total == 0 {
        0.0
    } else {
        diff_total as f64 / union_total as f64
    };

    VendorDriftFinding {
        vendor_name: vendor_name.to_owned(),
        consumer_repo: consumer_repo.to_owned(),
        vendor_prefix: vendor_prefix.to_owned(),
        reference_repo: reference_repo.to_owned(),
        status,
        shared_files,
        modified_files,
        vendor_only_files,
        upstream_only_files,
        drift_ratio,
    }
}

// ---------------------------------------------------------------------------
// Shared AST / path helpers
// ---------------------------------------------------------------------------

fn is_runtime_rust_path(rel_path: &str) -> bool {
    let normalized = rel_path.replace('\\', "/");
    if !normalized.ends_with(".rs") {
        return false;
    }
    let trimmed = normalized.trim_start_matches("./");
    let segments: Vec<&str> = trimmed.split('/').collect();
    if segments.iter().any(|seg| {
        matches!(
            *seg,
            "tests" | "benches" | "examples" | "target" | "build.rs"
        )
    }) {
        return false;
    }
    if let Some(file_name) = segments.last()
        && (*file_name == "tests.rs"
            || file_name.ends_with("_test.rs")
            || file_name.ends_with("_tests.rs"))
    {
        return false;
    }
    true
}

fn item_has_cfg_test(item: &syn::Item) -> bool {
    match item {
        syn::Item::Const(i) => has_cfg_test(&i.attrs),
        syn::Item::Enum(i) => has_cfg_test(&i.attrs),
        syn::Item::ExternCrate(i) => has_cfg_test(&i.attrs),
        syn::Item::Fn(i) => has_cfg_test(&i.attrs),
        syn::Item::ForeignMod(i) => has_cfg_test(&i.attrs),
        syn::Item::Impl(i) => has_cfg_test(&i.attrs),
        syn::Item::Macro(i) => has_cfg_test(&i.attrs),
        syn::Item::Mod(i) => has_cfg_test(&i.attrs),
        syn::Item::Static(i) => has_cfg_test(&i.attrs),
        syn::Item::Struct(i) => has_cfg_test(&i.attrs),
        syn::Item::Trait(i) => has_cfg_test(&i.attrs),
        syn::Item::TraitAlias(i) => has_cfg_test(&i.attrs),
        syn::Item::Type(i) => has_cfg_test(&i.attrs),
        syn::Item::Union(i) => has_cfg_test(&i.attrs),
        syn::Item::Use(i) => has_cfg_test(&i.attrs),
        _ => false,
    }
}

fn has_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if attr.path().is_ident("test") {
            return true;
        }
        if !attr.path().is_ident("cfg") {
            return false;
        }
        let mut found = false;
        let _ = attr.parse_nested_meta(|meta| {
            if cfg_meta_has_test(&meta) {
                found = true;
            }
            Ok(())
        });
        found
    })
}

fn cfg_meta_has_test(meta: &syn::meta::ParseNestedMeta<'_>) -> bool {
    if meta.path.is_ident("test") {
        return true;
    }
    if meta.path.is_ident("not") {
        let _ = meta.parse_nested_meta(|_| Ok(()));
        return false;
    }
    if meta.path.is_ident("all") || meta.path.is_ident("any") {
        let mut found = false;
        let _ = meta.parse_nested_meta(|nested| {
            if cfg_meta_has_test(&nested) {
                found = true;
            }
            Ok(())
        });
        return found;
    }
    false
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn build_fat_edge_test_graph() -> UnitGraph {
        let mut packages = Vec::new();
        let mut resolve_nodes = Vec::new();

        let crates_io = "registry+https://github.com/rust-lang/crates.io-index";

        // 12 transitive deps under `mega-kit`
        let mut heavy_dep_entries = Vec::new();
        for i in 0..12 {
            let name = format!("mega-sub-{i}");
            let id = format!("{name} 1.0.0 ({crates_io})");
            packages.push(serde_json::json!({
                "name": name,
                "version": "1.0.0",
                "id": id,
                "source": crates_io,
                "manifest_path": format!("/cargo/{name}/Cargo.toml"),
                "dependencies": [],
                "targets": [{ "kind": ["lib"] }]
            }));
            resolve_nodes.push(serde_json::json!({
                "id": id,
                "dependencies": [],
                "deps": [],
                "features": []
            }));
            heavy_dep_entries.push(serde_json::json!({
                "name": name.replace('-', "_"),
                "pkg": id,
                "dep_kinds": [{ "kind": null, "target": null }]
            }));
        }

        let mega_id = format!("mega-kit 1.0.0 ({crates_io})");
        packages.push(serde_json::json!({
            "name": "mega-kit",
            "version": "1.0.0",
            "id": mega_id,
            "source": crates_io,
            "manifest_path": "/cargo/mega-kit/Cargo.toml",
            "dependencies": [],
            "targets": [{ "kind": ["lib"] }]
        }));
        resolve_nodes.push(serde_json::json!({
            "id": mega_id,
            "dependencies": [],
            "deps": heavy_dep_entries,
            "features": []
        }));

        // 2 transitive deps under `tiny-leaf`
        let mut light_dep_entries = Vec::new();
        for i in 0..2 {
            let name = format!("tiny-sub-{i}");
            let id = format!("{name} 1.0.0 ({crates_io})");
            packages.push(serde_json::json!({
                "name": name,
                "version": "1.0.0",
                "id": id,
                "source": crates_io,
                "manifest_path": format!("/cargo/{name}/Cargo.toml"),
                "dependencies": [],
                "targets": [{ "kind": ["lib"] }]
            }));
            resolve_nodes.push(serde_json::json!({
                "id": id,
                "dependencies": [],
                "deps": [],
                "features": []
            }));
            light_dep_entries.push(serde_json::json!({
                "name": name.replace('-', "_"),
                "pkg": id,
                "dep_kinds": [{ "kind": null, "target": null }]
            }));
        }

        let tiny_id = format!("tiny-leaf 1.0.0 ({crates_io})");
        packages.push(serde_json::json!({
            "name": "tiny-leaf",
            "version": "1.0.0",
            "id": tiny_id,
            "source": crates_io,
            "manifest_path": "/cargo/tiny-leaf/Cargo.toml",
            "dependencies": [],
            "targets": [{ "kind": ["lib"] }]
        }));
        resolve_nodes.push(serde_json::json!({
            "id": tiny_id,
            "dependencies": [],
            "deps": light_dep_entries,
            "features": []
        }));

        // First-party workspace members: `app-narrow` and `app-wide`
        let narrow_id = "app-narrow 0.1.0 (path+file:///ws/repo-alpha/crates/app-narrow)";
        let wide_id = "app-wide 0.1.0 (path+file:///ws/repo-alpha/crates/app-wide)";

        packages.push(serde_json::json!({
            "name": "app-narrow",
            "version": "0.1.0",
            "id": narrow_id,
            "source": null,
            "manifest_path": "/ws/repo-alpha/crates/app-narrow/Cargo.toml",
            "dependencies": [
                { "name": "mega-kit", "req": "^1.0", "kind": null, "target": null, "rename": null },
                { "name": "tiny-leaf", "req": "^1.0", "kind": null, "target": null, "rename": null }
            ],
            "targets": [{ "kind": ["lib"] }]
        }));
        resolve_nodes.push(serde_json::json!({
            "id": narrow_id,
            "dependencies": [],
            "deps": [
                { "name": "mega_kit", "pkg": mega_id, "dep_kinds": [{ "kind": null, "target": null }] },
                { "name": "tiny_leaf", "pkg": tiny_id, "dep_kinds": [{ "kind": null, "target": null }] }
            ],
            "features": []
        }));

        packages.push(serde_json::json!({
            "name": "app-wide",
            "version": "0.1.0",
            "id": wide_id,
            "source": null,
            "manifest_path": "/ws/repo-alpha/crates/app-wide/Cargo.toml",
            "dependencies": [
                { "name": "mega-kit", "req": "^1.0", "kind": null, "target": null, "rename": null }
            ],
            "targets": [{ "kind": ["lib"] }]
        }));
        resolve_nodes.push(serde_json::json!({
            "id": wide_id,
            "dependencies": [],
            "deps": [
                { "name": "mega_kit", "pkg": mega_id, "dep_kinds": [{ "kind": null, "target": null }] }
            ],
            "features": []
        }));

        let meta_json = serde_json::json!({
            "packages": packages,
            "workspace_members": [narrow_id, wide_id],
            "workspace_root": "/ws/repo-alpha",
            "resolve": { "nodes": resolve_nodes }
        })
        .to_string();

        let owned = BTreeMap::from([("repo-alpha".to_owned(), "/ws/repo-alpha".to_owned())]);
        UnitGraph::from_cargo_metadata_json(&[("repo-alpha", &meta_json)], &owned)
            .expect("valid cargo metadata JSON")
    }

    #[test]
    fn fat_dep_edge_flags_narrow_heavy_dep_and_skips_wide_or_light() {
        let graph = build_fat_edge_test_graph();

        let mut sources = BTreeMap::new();
        sources.insert(
            (
                "repo-alpha".to_owned(),
                "crates/app-narrow/src/lib.rs".to_owned(),
            ),
            r#"
use mega_kit::{encode, util::Digest};
use tiny_leaf::ping;

pub fn run(data: &[u8]) -> usize {
    let _ = ping();
    let _ = encode(data);
    let _ = mega_kit::encode(data);
    let _d = Digest::default();
    data.len()
}
"#
            .to_owned(),
        );
        sources.insert(
            (
                "repo-alpha".to_owned(),
                "crates/app-wide/src/lib.rs".to_owned(),
            ),
            r#"
use mega_kit::{s1, s2, s3, s4, s5, s6};

pub fn run() {
    let _ = (s1(), s2(), s3(), s4(), s5(), s6());
}
"#
            .to_owned(),
        );

        let findings = detect_fat_dep_edges(&graph, &sources, &ArchAuditConfig::default());
        assert_eq!(findings.len(), 1);
        let finding = &findings[0];
        assert_eq!(finding.consumer_repo, "repo-alpha");
        assert_eq!(finding.consumer_crate, "app-narrow");
        assert_eq!(finding.heavy_dep_crate, "mega-kit");
        assert_eq!(finding.heavy_dep_transitive_count, 12);
        assert_eq!(
            finding.used_symbols,
            vec!["encode".to_owned(), "util::Digest".to_owned()]
        );
        assert_eq!(finding.estimated_deps_saved, 13);
        assert!(finding.recommendation.contains("#![no_std]"));
    }

    #[test]
    fn pure_core_carving_flags_mixed_crate_and_skips_already_pure_crate() {
        let mut pure_calc = String::new();
        for i in 0..8 {
            pure_calc.push_str(&format!(
                "pub fn compute_{i}(x: i64, y: i64) -> i64 {{\n\
                 \tlet a = x.wrapping_add({i});\n\
                 \tlet b = y.wrapping_mul(3);\n\
                 \tlet c = a ^ b;\n\
                 \tlet d = c.wrapping_sub(7);\n\
                 \tlet e = d.wrapping_add(a);\n\
                 \tlet f = e.wrapping_mul(2);\n\
                 \tlet g = f.wrapping_add(11);\n\
                 \tlet h = g.wrapping_sub(b);\n\
                 \tlet j = h.wrapping_add(c);\n\
                 \tlet k = j.wrapping_mul(5);\n\
                 \tlet m = k.wrapping_sub(d);\n\
                 \tlet n = m.wrapping_add(e);\n\
                 \tlet p = n.wrapping_sub(f);\n\
                 \tp + g\n\
                 }}\n\n"
            ));
        }
        assert!(pure_calc.lines().count() >= 120);

        let mut sources = BTreeMap::new();
        // Mixed crate: has I/O in `src/http.rs` + large pure `src/calc.rs`.
        sources.insert(
            (
                "svc-repo".to_owned(),
                "crates/billing/src/http.rs".to_owned(),
            ),
            r#"
use std::net::TcpListener;

pub fn serve() -> Result<(), String> {
    let _ = TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    Ok(())
}
"#
            .to_owned(),
        );
        sources.insert(
            (
                "svc-repo".to_owned(),
                "crates/billing/src/calc.rs".to_owned(),
            ),
            pure_calc.clone(),
        );

        // Already-pure crate: 0 I/O files -> MUST NOT be flagged.
        sources.insert(
            (
                "pure-repo".to_owned(),
                "crates/math-core/src/calc.rs".to_owned(),
            ),
            pure_calc,
        );

        let candidates = detect_pure_core_candidates(&sources, &ArchAuditConfig::default());
        assert_eq!(candidates.len(), 1);
        let c = &candidates[0];
        assert_eq!(c.repo, "svc-repo");
        assert_eq!(c.crate_dir, "crates/billing");
        assert_eq!(c.io_file_count, 1);
        assert_eq!(c.pure_file_count, 1);
        assert_eq!(c.pure_fn_count, 8);
        assert!(c.pure_lines >= 120);
        assert_eq!(c.pure_files, vec!["crates/billing/src/calc.rs".to_owned()]);
        assert_eq!(c.suggested_core_crate, "billing-core");
    }

    #[test]
    fn vendor_drift_detects_identical_and_diverged_against_upstream_and_peers() {
        let mut sources = BTreeMap::new();
        // Canonical upstream `foo`
        sources.insert(
            ("foo".to_owned(), "src/lib.rs".to_owned()),
            "pub fn answer() -> u32 { 42 }\n".to_owned(),
        );
        // `repo-a` vendors `foo` identically
        sources.insert(
            ("repo-a".to_owned(), "vendor/foo/src/lib.rs".to_owned()),
            "pub fn answer() -> u32 { 42 }\n".to_owned(),
        );
        // `repo-b` vendors `foo` with a modification
        sources.insert(
            ("repo-b".to_owned(), "vendor/foo/src/lib.rs".to_owned()),
            "pub fn answer() -> u32 { 99 }\n".to_owned(),
        );

        // Pairwise drift when canonical upstream `bar` is not present
        sources.insert(
            (
                "repo-c".to_owned(),
                "vendor/sources/bar/src/lib.rs".to_owned(),
            ),
            "pub const V: u32 = 1;\n".to_owned(),
        );
        sources.insert(
            (
                "repo-d".to_owned(),
                "vendor/sources/bar/src/lib.rs".to_owned(),
            ),
            "pub const V: u32 = 2;\n".to_owned(),
        );

        let drifts = detect_vendor_drift(&sources);
        assert_eq!(drifts.len(), 3);

        // Diverged findings come first, sorted by drift_ratio desc, then (vendor_name, consumer_repo).
        assert_eq!(drifts[0].status, VendorDriftStatus::Diverged);
        assert_eq!(drifts[0].vendor_name, "bar");
        assert_eq!(drifts[0].consumer_repo, "repo-d");
        assert_eq!(drifts[0].reference_repo, "repo-c");
        assert_eq!(drifts[0].modified_files, vec!["src/lib.rs".to_owned()]);
        assert!((drifts[0].drift_ratio - 1.0).abs() < f64::EPSILON);

        assert_eq!(drifts[1].status, VendorDriftStatus::Diverged);
        assert_eq!(drifts[1].vendor_name, "foo");
        assert_eq!(drifts[1].consumer_repo, "repo-b");
        assert_eq!(drifts[1].reference_repo, "foo");
        assert_eq!(drifts[1].shared_files, 1);
        assert_eq!(drifts[1].modified_files, vec!["src/lib.rs".to_owned()]);
        assert!(drifts[1].vendor_only_files.is_empty());
        assert!(drifts[1].upstream_only_files.is_empty());
        assert!((drifts[1].drift_ratio - 1.0).abs() < f64::EPSILON);

        assert_eq!(drifts[2].status, VendorDriftStatus::Identical);
        assert_eq!(drifts[2].vendor_name, "foo");
        assert_eq!(drifts[2].consumer_repo, "repo-a");
        assert_eq!(drifts[2].reference_repo, "foo");
        assert_eq!(drifts[2].shared_files, 1);
        assert!(drifts[2].modified_files.is_empty());
        assert!((drifts[2].drift_ratio - 0.0).abs() < f64::EPSILON);
    }

    #[test]
    fn run_arch_audit_is_deterministic_across_insertion_orders() {
        let entries: Vec<((String, String), String)> = vec![
            (
                ("foo".to_owned(), "src/lib.rs".to_owned()),
                "pub fn v() -> u8 { 1 }\n".to_owned(),
            ),
            (
                ("repo-z".to_owned(), "vendor/foo/src/lib.rs".to_owned()),
                "pub fn v() -> u8 { 2 }\n".to_owned(),
            ),
            (
                ("repo-a".to_owned(), "vendor/foo/src/lib.rs".to_owned()),
                "pub fn v() -> u8 { 1 }\n".to_owned(),
            ),
            (
                ("svc".to_owned(), "src/io.rs".to_owned()),
                "use tokio::runtime::Runtime;\npub fn boot(_: Runtime) {}\n".to_owned(),
            ),
            (
                ("svc".to_owned(), "src/core.rs".to_owned()),
                (0..6)
                    .map(|i| {
                        format!(
                            "pub fn f{i}(x: i32) -> i32 {{\n{}\n    x\n}}\n",
                            "    let _ = x;\n".repeat(20)
                        )
                    })
                    .collect::<String>(),
            ),
        ];

        let forward: BTreeMap<_, _> = entries.iter().cloned().collect();
        let reverse: BTreeMap<_, _> = entries.into_iter().rev().collect();

        let cfg = ArchAuditConfig::default();
        let report_fwd = run_arch_audit(&forward, None, &cfg);
        let report_rev = run_arch_audit(&reverse, None, &cfg);

        assert_eq!(report_fwd, report_rev);
        assert_eq!(report_fwd.pure_core_candidates.len(), 1);
        assert_eq!(report_fwd.vendor_drifts.len(), 2);
    }
}
