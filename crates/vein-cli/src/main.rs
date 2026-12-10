//! Thin CLI adapter for `vein-core`.
//!
//! Usage:
//!   vein [--json | --sarif] [--include-same-repo | --cross-repo-only] [--lang LIST]
//!        [--deps MODE] [--dep-scope SCOPE] [--include-private-deps] [--owned-org ORG]...
//!        [--offline] [--plan-shared-libs]
//!        [--extract | --fix] [--apply] [--verify] [--verify-cmd CMD] [--extract-to REL_PATH]
//!        [--extract-nickel REL_PATH]
//!        [--parameterize | --parameterize-closures] [--max-params N] [--semantic]
//!        [--extract-methods | --extract-traits] [--extract-blocks] [--inline-private]
//!        [--inline-cross-file] [--cross-crate] [--create-shared-crate] [--delegate-deps]
//!        [--blocks] [--explain-diffs] [--min-jaccard F] [--min-containment F]
//!        [--max-matches N] [--min-tokens N] [--include-tests] [--exclude GLOB]... [--jobs N]
//!        [--no-cache] [--cache-stats] [--clear-cache] [--config PATH] [--save-baseline PATH]
//!        [--baseline PATH] [--emit-cairn DIR [--max-cairn-proposals N]]
//!        [--emit-extract-dag DIR [--max-extract-bundles N]]
//!        [--emit-mneme PATH --base-rev HEX --scope CLASS:LOCAL --idempotency-key KEY]
//!        <REPO_DIR>...
//!   vein mcp      (read-only MCP stdio server; scan a directory named `mcp` as `./mcp`)
//!
//! Modules: [`cli`] (argument parsing), [`deps`] (dependency resolution), [`walk`]
//! (repository traversal), [`cache`] (incremental extraction cache), [`runner`]
//! (apply/verify/rollback), [`render`] (human & JSON output), [`mcp`] (MCP server).

mod cache;
mod cli;
mod deps;
mod mcp;
mod render;
mod runner;
mod walk;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;

use vein_core::cairn::{emit_cairn_proposals, emit_unit_graph_cairn_proposals};
use vein_core::config::VeinFileConfig;
use vein_core::extract::{
    AutoParameterize, BlockExtractionPolicy, CreateSharedCratePolicy, CrossCrateExtraction,
    DEFAULT_NICKEL_MIN_TOKENS, DepDelegationPolicy, ExtractConfig, ExtractionActionKind,
    ExtractionPlan, ManualPlanReason, MethodExtraction, NickelExtractConfig, PrivateInlinePolicy,
    SemanticInferencePolicy, SourceKey, plan_extractions_with_unit_graph, plan_nickel_extractions,
    validate_nickel_target,
};
use vein_core::extract_dag::{ExtractDagConfig, build_extract_dag};
use vein_core::index::{AnalysisConfig, AnalysisReport, BlockDetectionPolicy};
use vein_core::ratchet::{BaselineSnapshot, diff_against_baseline};
use vein_core::unit_graph::{UnitGraph, plan_shared_lib_bundles};
use vein_core::workspace::WorkspaceGraph;
use vein_core::{Analyzer, CrossRepoPolicy, SourceLanguage, SourceRole, TestPolicy};

use crate::cache::{CacheKey, CacheStats, DepCache, ScanCache};
use crate::cli::{
    BlockDetection, BlockExtractionMode, CacheOptions, CliArgs, CreateSharedCrateMode,
    CrossCrateMode, DepDelegationMode, DiffExplanation, ExtractMode, MethodExtractionMode,
    OutputFormat, ParameterizeMode, PrivateInlineMode, RustExtraction, SemanticMode, VerifyMode,
};
use crate::deps::{DepDepth, DepEcosystem, DepResolveOptions, DepsMode};
use crate::render::{CratePlacements, LanguageCounts};
use crate::runner::{ActionOutcome, ActionStatus, ApplyCtx, execute_plan};
use crate::walk::{
    WalkOptions, resolve_repo_name, walk_cargo_manifests, walk_dep_source_files, walk_source_files,
};

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    if let (Some(first), None) = (args.next(), args.next())
        && first == "mcp"
    {
        return match mcp::run_mcp_stdio() {
            Ok(()) => ExitCode::SUCCESS,
            Err(msg) => {
                eprintln!("vein mcp: {msg}");
                ExitCode::FAILURE
            }
        };
    }
    let cli = cli::parse_env();
    match run(&cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("vein: {msg}");
            ExitCode::FAILURE
        }
    }
}

/// Indexed repositories: report plus the inputs the extraction runner needs.
struct Scan {
    report: AnalysisReport,
    cross_repo: CrossRepoPolicy,
    excludes: Vec<String>,
    /// Writable first-party repository roots ONLY (never external registry/git/Nix store
    /// dependency roots).
    repo_roots: BTreeMap<String, PathBuf>,
    /// Read-only dependency roots keyed by `repo_id`, used strictly for lazy read-only
    /// source loading when a dependency file appears in a winning match/cluster.
    dep_roots: BTreeMap<String, PathBuf>,
    /// Every read-only dependency `repo_id` that must never be mutated by extraction.
    read_only_repos: BTreeSet<String>,
    /// Captured first-party sources of every scanned language, keyed by `(repo, rel_path)`.
    sources: BTreeMap<SourceKey, String>,
    /// Files indexed per language.
    language_counts: LanguageCounts,
    /// Captured `cargo metadata --format-version 1` JSON payloads for `UnitGraph`.
    cargo_metadata_json: Vec<(String, String)>,
    /// Captured `unit2nix` v2 `build-plan.json` payloads for `UnitGraph`.
    unit2nix_plans: Vec<(String, String)>,
    /// Canonicalized owned repository roots for `UnitGraph::from_cargo_metadata_json`.
    owned_repo_roots: BTreeMap<String, String>,
}

fn validate_unit_interval(name: &str, value: f64) -> Result<(), String> {
    if !value.is_finite() || !(0.0..=1.0).contains(&value) {
        return Err(format!("{name} must be finite and within 0.0..=1.0"));
    }
    Ok(())
}

fn load_file_config(cli: &CliArgs) -> Result<VeinFileConfig, String> {
    let Some(path) = &cli.config else {
        return Ok(VeinFileConfig::default());
    };
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read config {}: {e}", path.display()))?;
    VeinFileConfig::parse_toml(&text).map_err(|e| format!("invalid config {}: {e}", path.display()))
}

fn scan(cli: &CliArgs, file_cfg: &VeinFileConfig) -> Result<Scan, String> {
    let base = AnalysisConfig {
        cross_repo: cli.resolved_cross_repo_policy(),
        test_policy: TestPolicy::ExcludeTests,
        min_jaccard: cli.min_jaccard,
        min_containment: cli.min_containment,
        max_matches: cli.max_matches,
        ..Default::default()
    };
    let mut cfg = file_cfg.apply_to_analysis_config(base);
    if let Some(policy) = cli.cross_repo {
        cfg.cross_repo = policy;
    }
    if cli.include_tests {
        cfg.test_policy = TestPolicy::IncludeTests;
    }
    if let Some(j) = cli.explicit_min_jaccard {
        cfg.min_jaccard = j;
    }
    if let Some(c) = cli.explicit_min_containment {
        cfg.min_containment = c;
    }
    if let Some(m) = cli.explicit_max_matches {
        cfg.max_matches = m;
    }
    if let Some(min_tokens) = cli.min_tokens {
        cfg.min_fn_tokens = min_tokens;
    }
    if cli.features.blocks == BlockDetection::SubFunctionBlocks {
        let threshold = cli.min_tokens.or(file_cfg.min_block_tokens).unwrap_or(20);
        cfg.block_detection = BlockDetectionPolicy::Enabled {
            min_block_tokens: threshold,
        };
    }
    cfg.dep_match_scope = cli.dep_scope;
    cfg.dep_public_only = cli.dep_public_only();
    validate_unit_interval("--min-jaccard", cfg.min_jaccard)?;
    validate_unit_interval("--min-containment", cfg.min_containment)?;

    let min_block_tokens = match cfg.block_detection {
        BlockDetectionPolicy::Disabled => None,
        BlockDetectionPolicy::Enabled { min_block_tokens } => Some(min_block_tokens),
    };
    let mut excludes = file_cfg.exclude.clone();
    excludes.extend(cli.excludes.iter().cloned());
    let walk_opts = WalkOptions {
        include_tests: cfg.test_policy != TestPolicy::ExcludeTests,
        excludes: excludes.clone(),
    };
    let capture_sources = cli.extract_mode != ExtractMode::Off
        || cli.features.explain_diffs == DiffExplanation::Hunks
        || cli.plan_shared_libs
        || cli.emit_extract_dag.is_some()
        || (cli.emit_cairn.is_some() && cli.deps != DepsMode::None);

    let repos = resolve_repo_names(&cli.repos)?;
    let cache_key = CacheKey::with_blocks(cfg.min_fn_tokens, cfg.min_file_tokens, min_block_tokens);
    let mut cache = ScanCache::open(&cli.cache, cache_key)?;
    let cross_repo = cfg.cross_repo;
    let dep_match_scope = cfg.dep_match_scope;
    let mut analyzer = Analyzer::new(cfg);
    let mut repo_roots = BTreeMap::new();
    let mut owned_repo_roots = BTreeMap::new();
    let mut dep_roots = BTreeMap::new();
    let mut read_only_repos = BTreeSet::new();
    let mut sources = BTreeMap::new();
    let mut language_counts = LanguageCounts::new();
    for (repo_name, repo_dir) in repos {
        let files = walk_source_files(repo_dir, &walk_opts, &cli.languages)?;
        cache.ingest_files(&mut analyzer, &repo_name, &files);
        for (_, lang) in &files {
            *language_counts.entry(*lang).or_default() += 1;
        }
        if capture_sources {
            for (file, _) in files {
                sources.insert((repo_name.clone(), file.rel_path), file.source);
            }
        }
        let canonical = fs::canonicalize(repo_dir).unwrap_or_else(|_| repo_dir.clone());
        owned_repo_roots.insert(repo_name.clone(), canonical.to_string_lossy().into_owned());
        repo_roots.insert(repo_name, repo_dir.clone());
    }

    let mut cargo_metadata_json = Vec::new();
    let mut unit2nix_plans = Vec::new();
    let mut dep_stats = CacheStats {
        entries: 0,
        hits: 0,
        misses: 0,
    };
    let mut scanned_dep_cache = false;

    if cli.deps != DepsMode::None
        || cli.plan_shared_libs
        || cli.emit_extract_dag.is_some()
        || cli.features.delegate_deps == DepDelegationMode::Enabled
    {
        let repo_pairs: Vec<(String, PathBuf)> = repo_roots
            .iter()
            .map(|(name, dir)| (name.clone(), dir.clone()))
            .collect();
        let dep_opts = if cli.deps != DepsMode::None {
            DepResolveOptions {
                mode: cli.deps,
                offline: cli.offline,
                require_locked: false,
                owned_orgs: cli.owned_orgs.clone(),
                languages: cli.languages.clone(),
            }
        } else {
            // `--plan-shared-libs` without `--deps`: collect Cargo metadata and unit2nix
            // build plans for UnitGraph construction without indexing dependency sources.
            DepResolveOptions {
                mode: DepsMode::Direct,
                offline: cli.offline,
                require_locked: false,
                owned_orgs: cli.owned_orgs.clone(),
                languages: BTreeSet::from([SourceLanguage::Rust]),
            }
        };
        let resolved = deps::resolve_dependencies(&repo_pairs, &dep_opts)?;
        for warning in &resolved.warnings {
            eprintln!("vein: warning: {warning}");
        }
        cargo_metadata_json = resolved.cargo_metadata_json;
        unit2nix_plans = resolved.unit2nix_plans;

        if cli.deps != DepsMode::None {
            // `ScanCache::open` already honored `--clear-cache` (including `vein/deps/`).
            let dep_cache = DepCache::open(&CacheOptions {
                clear_first: false,
                ..cli.cache
            })?;
            for dep in resolved.deps {
                let role = match dep.depth {
                    DepDepth::OwnedFirstParty => SourceRole::FirstParty,
                    DepDepth::Direct => SourceRole::DirectDependency,
                    DepDepth::Transitive => SourceRole::TransitiveDependency,
                };
                let skip_nested_cargo = dep.ecosystem == DepEcosystem::Cargo;
                let files = match walk_dep_source_files(
                    &dep.root_dir,
                    &walk_opts,
                    &cli.languages,
                    skip_nested_cargo,
                ) {
                    Ok(files) => files,
                    Err(err) => {
                        eprintln!("vein: warning: skipped dep `{}`: {err}", dep.repo_id);
                        continue;
                    }
                };
                analyzer.set_repo_role(&dep.repo_id, role, Some(dep.package_name.clone()));
                for (_, lang) in &files {
                    *language_counts.entry(*lang).or_default() += 1;
                }

                if dep.depth == DepDepth::OwnedFirstParty {
                    cache.ingest_files(&mut analyzer, &dep.repo_id, &files);
                    if dep.ecosystem == DepEcosystem::Cargo {
                        owned_repo_roots.insert(
                            dep.repo_id.clone(),
                            dep.root_dir.to_string_lossy().into_owned(),
                        );
                    }
                    // Keep `repo_roots` strictly restricted to CLI-specified `<REPO_DIR>...`:
                    // `--deps owned` / `--owned-org` discovered repos participate in analysis
                    // and `UnitGraph` as owned first-party units, but stay read-only to `--apply`.
                    read_only_repos.insert(dep.repo_id.clone());
                    dep_roots.insert(dep.repo_id, dep.root_dir);
                } else {
                    scanned_dep_cache = true;
                    let stats = dep_cache.load_or_extract_package(
                        &dep.cache_key,
                        cache_key,
                        &files,
                        &mut analyzer,
                        &dep.repo_id,
                    )?;
                    dep_stats.entries += stats.entries;
                    dep_stats.hits += stats.hits;
                    dep_stats.misses += stats.misses;
                    read_only_repos.insert(dep.repo_id.clone());
                    dep_roots.insert(dep.repo_id, dep.root_dir);
                }
            }
        }
    }

    let (stats, save_error) = cache.finish();
    if let Some(e) = save_error {
        eprintln!("vein: warning: extraction cache not saved: {e}");
    }
    if cli.cache.print_stats {
        eprintln!(
            "vein: extraction cache: {} entries, {} hits, {} misses",
            stats.entries, stats.hits, stats.misses
        );
        if scanned_dep_cache {
            eprintln!(
                "vein: dependency cache: {} entries, {} hits, {} misses",
                dep_stats.entries, dep_stats.hits, dep_stats.misses
            );
        }
    }
    let report =
        file_cfg.filter_report_for_policies(analyzer.finish(), cross_repo, dep_match_scope);
    Ok(Scan {
        report,
        cross_repo,
        excludes,
        repo_roots,
        dep_roots,
        read_only_repos,
        sources,
        language_counts,
        cargo_metadata_json,
        unit2nix_plans,
        owned_repo_roots,
    })
}

fn build_workspace_graph(
    repos: &BTreeSet<&str>,
    repo_roots: &BTreeMap<String, PathBuf>,
    excludes: &[String],
) -> Result<WorkspaceGraph, String> {
    let mut manifests = BTreeMap::new();
    let walk_opts = WalkOptions {
        include_tests: false,
        excludes: excludes.to_vec(),
    };
    for repo in repos {
        let Some(root) = repo_roots.get(*repo) else {
            continue;
        };
        for (rel_path, text) in walk_cargo_manifests(root, &walk_opts)? {
            manifests.insert(((*repo).to_owned(), rel_path), text);
        }
    }
    Ok(WorkspaceGraph::from_manifests(&manifests))
}

/// Where to extract clones spanning two crates of one repository, keyed by
/// `(repo, crate, crate)` with crate names ordered. Manifests are read only for repos
/// that have such clones.
fn crate_placements(
    report: &AnalysisReport,
    repo_roots: &BTreeMap<String, PathBuf>,
    excludes: &[String],
) -> Result<CratePlacements, String> {
    let same_repo: Vec<_> = report
        .matches
        .iter()
        .filter(|m| m.left.repo == m.right.repo && m.left.path != m.right.path)
        .collect();
    let repos: BTreeSet<&str> = same_repo.iter().map(|m| m.left.repo.as_str()).collect();
    let graph = build_workspace_graph(&repos, repo_roots, excludes)?;

    let mut placements = CratePlacements::new();
    for m in same_repo {
        let repo = m.left.repo.as_str();
        let (Some(left), Some(right)) = (
            graph.crate_for_file(repo, &m.left.path),
            graph.crate_for_file(repo, &m.right.path),
        ) else {
            continue;
        };
        let ((left, left_path), (right, right_path)) = if left.name <= right.name {
            ((left, &m.left.path), (right, &m.right.path))
        } else {
            ((right, &m.right.path), (left, &m.left.path))
        };
        let key = (repo.to_owned(), left.name.clone(), right.name.clone());
        if left.name == right.name || placements.contains_key(&key) {
            continue;
        }
        if let Some(rec) = graph.recommend_shared_crate(repo, left_path, right_path) {
            placements.insert(key, rec);
        }
    }
    Ok(placements)
}

/// Pair each input path with its repository name (in input order), refusing names shared
/// by several input paths so no repository is silently dropped or merged.
fn resolve_repo_names(repo_dirs: &[PathBuf]) -> Result<Vec<(String, &PathBuf)>, String> {
    let named: Vec<(String, &PathBuf)> = repo_dirs
        .iter()
        .map(|dir| (resolve_repo_name(dir), dir))
        .collect();
    let mut by_name: BTreeMap<&str, Vec<&PathBuf>> = BTreeMap::new();
    for (name, dir) in &named {
        by_name.entry(name.as_str()).or_default().push(dir);
    }
    let ambiguous: Vec<String> = by_name
        .iter()
        .filter(|(_, dirs)| dirs.len() > 1)
        .map(|(name, dirs)| {
            let paths: Vec<String> = dirs.iter().map(|d| d.display().to_string()).collect();
            format!(
                "ambiguous repository name `{name}` for multiple input paths: {}",
                paths.join(", ")
            )
        })
        .collect();
    if ambiguous.is_empty() {
        Ok(named)
    } else {
        Err(ambiguous.join("; "))
    }
}

/// Error naming every path left unrestored by a failed rollback, if any.
fn rollback_failure(outcomes: &[ActionOutcome]) -> Option<String> {
    let mut any = false;
    let mut paths = BTreeSet::new();
    for outcome in outcomes {
        if let ActionStatus::RollbackFailed {
            unrestored_paths, ..
        } = &outcome.status
        {
            any = true;
            paths.extend(unrestored_paths.iter().map(String::as_str));
        }
    }
    any.then(|| {
        format!(
            "rollback failed; apply halted and these paths may hold partial edits: {}",
            paths.into_iter().collect::<Vec<_>>().join(", ")
        )
    })
}

/// Whether `path` belongs to a non-Rust language frontend (never given to the Rust-only
/// planner and rewriter; `.ncl` bindings are planned separately by `--extract-nickel`).
fn is_non_rust_source(path: &str) -> bool {
    SourceLanguage::from_path(path).is_some_and(|lang| lang != SourceLanguage::Rust)
}

/// Name the actual reason on Tier 2 plans for non-Rust clones: the planner only saw that
/// their sources were unavailable, because [`run`] withholds them from it.
fn label_non_rust_manual_plans(plan: &mut ExtractionPlan) {
    for manual in &mut plan.manual_plans {
        let Some(lang) = [&manual.left.path, &manual.right.path]
            .into_iter()
            .find_map(|path| {
                SourceLanguage::from_path(path).filter(|l| *l != SourceLanguage::Rust)
            })
        else {
            continue;
        };
        if let ManualPlanReason::NotAutoExtractable { detail } = &mut manual.reason {
            *detail = format!("{lang} source: automatic extraction supports Rust only");
        }
    }
}

/// Resolve a read-only dependency file path safely (relative, no `..`, no symlinks).
pub(crate) fn safe_dep_read_path(root: &Path, rel: &str) -> Option<PathBuf> {
    let mut abs = root.to_path_buf();
    let mut has_normal = false;
    for comp in Path::new(rel).components() {
        match comp {
            Component::Normal(part) => {
                has_normal = true;
                abs.push(part);
                let meta = fs::symlink_metadata(&abs).ok()?;
                if meta.file_type().is_symlink() {
                    return None;
                }
            }
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    if !has_normal {
        return None;
    }
    fs::symlink_metadata(&abs)
        .ok()
        .is_some_and(|m| m.file_type().is_file())
        .then_some(abs)
}

/// Compute `<crate_prefix>src/lib.rs` and every ancestor/leaf module file
/// (`<crate_prefix>src/<a>.rs` and `<crate_prefix>src/<a>/mod.rs`) along a dependency Rust
/// file path so `dep_delegate::resolve_pub_dep_fn_path` can verify every `pub mod` /
/// `pub use` link (and catch ambiguous `a.rs` + `a/mod.rs` pairs).
fn dep_module_chain_paths(rel_path: &str) -> Vec<String> {
    if SourceLanguage::from_path(rel_path) != Some(SourceLanguage::Rust) {
        return Vec::new();
    }
    let (crate_prefix, rel_under_src) = if let Some(rest) = rel_path.strip_prefix("src/") {
        ("", rest)
    } else if let Some(idx) = rel_path.find("/src/") {
        (&rel_path[..=idx], &rel_path[idx + 5..])
    } else {
        return Vec::new();
    };

    let mut paths = Vec::new();
    paths.push(format!("{crate_prefix}src/lib.rs"));

    if rel_under_src == "lib.rs" {
        return paths;
    }
    let Some(no_ext) = rel_under_src.strip_suffix(".rs") else {
        return paths;
    };
    let mut segments: Vec<&str> = no_ext.split('/').filter(|s| !s.is_empty()).collect();
    if segments.last().copied() == Some("mod") {
        segments.pop();
    }
    let mut joined = String::new();
    for seg in segments {
        if !joined.is_empty() {
            joined.push('/');
        }
        joined.push_str(seg);
        paths.push(format!("{crate_prefix}src/{joined}.rs"));
        paths.push(format!("{crate_prefix}src/{joined}/mod.rs"));
    }
    paths
}

/// Lazily read source files for read-only dependencies ONLY when they appear in a winning
/// match or seam cluster of `report`. When `include_module_chains` is true, also lazily
/// load `<crate_prefix>src/lib.rs` and ancestor module files via [`safe_dep_read_path`] so
/// `--delegate-deps` can prove public reachability. Never inserts into `repo_roots`.
fn load_matched_dep_sources(
    report: &AnalysisReport,
    dep_roots: &BTreeMap<String, PathBuf>,
    sources: &mut BTreeMap<SourceKey, String>,
    include_module_chains: bool,
) {
    if dep_roots.is_empty() {
        return;
    }
    let mut needed: BTreeSet<SourceKey> = BTreeSet::new();
    let mut record = |repo: &str, path: &str| {
        if !dep_roots.contains_key(repo) {
            return;
        }
        needed.insert((repo.to_owned(), path.to_owned()));
        if include_module_chains {
            for chain_path in dep_module_chain_paths(path) {
                needed.insert((repo.to_owned(), chain_path));
            }
        }
    };
    for m in &report.matches {
        record(&m.left.repo, &m.left.path);
        record(&m.right.repo, &m.right.path);
    }
    for cluster in &report.clusters {
        for member in &cluster.members {
            record(&member.repo, &member.path);
        }
    }
    for key in needed {
        if sources.contains_key(&key) {
            continue;
        }
        let Some(root) = dep_roots.get(&key.0) else {
            continue;
        };
        if let Some(abs) = safe_dep_read_path(root, &key.1)
            && let Ok(text) = fs::read_to_string(&abs)
        {
            sources.insert(key, text);
        }
    }
}

/// Build the unified [`UnitGraph`] from captured Cargo metadata, unit2nix v2 build plans,
/// and a `WorkspaceGraph` fallback for any writable repository lacking Cargo metadata.
fn build_unit_graph(
    cargo_metadata_json: &[(String, String)],
    unit2nix_plans: &[(String, String)],
    owned_repo_roots: &BTreeMap<String, String>,
    repo_roots: &BTreeMap<String, PathBuf>,
    excludes: &[String],
) -> Result<UnitGraph, String> {
    let mut graph = UnitGraph::default();
    if !cargo_metadata_json.is_empty() {
        let meta_refs: Vec<(&str, &str)> = cargo_metadata_json
            .iter()
            .map(|(repo, json)| (repo.as_str(), json.as_str()))
            .collect();
        match UnitGraph::from_cargo_metadata_json(&meta_refs, owned_repo_roots) {
            Ok(meta_graph) => graph.merge(meta_graph),
            Err(err) => eprintln!("vein: warning: cargo metadata unit graph skipped: {err}"),
        }
    }
    if !unit2nix_plans.is_empty() {
        let plan_refs: Vec<(&str, &str)> = unit2nix_plans
            .iter()
            .map(|(repo, json)| (repo.as_str(), json.as_str()))
            .collect();
        match UnitGraph::from_unit2nix_build_plan_json(&plan_refs) {
            Ok(nix_graph) => graph.merge(nix_graph),
            Err(err) => eprintln!("vein: warning: unit2nix build-plan unit graph skipped: {err}"),
        }
    }
    let covered_repos: BTreeSet<&str> = cargo_metadata_json
        .iter()
        .map(|(repo, _)| repo.as_str())
        .chain(unit2nix_plans.iter().map(|(repo, _)| repo.as_str()))
        .collect();
    let missing_repos: BTreeSet<&str> = repo_roots
        .keys()
        .map(String::as_str)
        .filter(|repo| !covered_repos.contains(repo))
        .collect();
    if !missing_repos.is_empty() {
        let ws = build_workspace_graph(&missing_repos, repo_roots, excludes)?;
        graph.merge(UnitGraph::from_workspace_graph(&ws));
    }
    Ok(graph)
}

fn build_extract_config(cli: &CliArgs, read_only_repos: BTreeSet<String>) -> ExtractConfig {
    let auto_parameterize = match cli.features.parameterize {
        ParameterizeMode::Off => AutoParameterize::Disabled,
        ParameterizeMode::Enabled { max_params } => AutoParameterize::Enabled { max_params },
        ParameterizeMode::WithClosures { max_params } => {
            AutoParameterize::WithClosures { max_params }
        }
    };
    let method_extraction = match cli.features.method_extraction {
        MethodExtractionMode::Off => MethodExtraction::Disabled,
        MethodExtractionMode::SameImplDelegate => MethodExtraction::SameImplDelegate,
        MethodExtractionMode::CrossStructAndTrait => MethodExtraction::CrossStructAndTrait,
    };
    let inline_private = match cli.features.inline_private {
        PrivateInlineMode::KeepWrappers => PrivateInlinePolicy::KeepWrappers,
        PrivateInlineMode::InlineSingleFilePrivate => PrivateInlinePolicy::InlineSingleFilePrivate,
        PrivateInlineMode::InlineCrossFilePrivate => PrivateInlinePolicy::InlineCrossFilePrivate,
    };
    let cross_crate = match cli.features.cross_crate {
        CrossCrateMode::Off => CrossCrateExtraction::Disabled,
        CrossCrateMode::Enabled => CrossCrateExtraction::Enabled,
    };
    let create_shared_crate = match cli.features.create_shared_crate {
        CreateSharedCrateMode::Off => CreateSharedCratePolicy::Disabled,
        CreateSharedCrateMode::Enabled => CreateSharedCratePolicy::Enabled,
    };
    let block_extraction = match cli.features.block_extraction {
        BlockExtractionMode::Off => BlockExtractionPolicy::Disabled,
        BlockExtractionMode::SameFileHelpers => BlockExtractionPolicy::Enabled,
    };
    let semantic_inference = match cli.features.semantic {
        SemanticMode::Off => SemanticInferencePolicy::Disabled,
        SemanticMode::LocalInference => SemanticInferencePolicy::Enabled,
    };
    let delegate_to_deps = match cli.features.delegate_deps {
        DepDelegationMode::Off => DepDelegationPolicy::Disabled,
        DepDelegationMode::Enabled => DepDelegationPolicy::Enabled,
    };
    ExtractConfig {
        extract_to: cli.extract_to.clone(),
        auto_parameterize,
        method_extraction,
        inline_private,
        cross_crate,
        block_extraction,
        semantic_inference,
        read_only_repos,
        create_shared_crate,
        delegate_to_deps,
    }
}

/// Plan `--extract-nickel` over writable scanned `.ncl` sources and merge it into `plan`,
/// adding those sources to `original_sources` so the runner checks and restores them.
/// Read-only dependency repos are strictly excluded.
fn plan_nickel(
    cli: &CliArgs,
    non_rust_sources: &BTreeMap<SourceKey, String>,
    repo_roots: &BTreeMap<String, PathBuf>,
    read_only_repos: &BTreeSet<String>,
    original_sources: &mut BTreeMap<SourceKey, String>,
    plan: &mut ExtractionPlan,
) {
    let Some(target) = &cli.extract_nickel else {
        return;
    };
    let ncl_sources: BTreeMap<SourceKey, String> = non_rust_sources
        .iter()
        .filter(|((repo, path), _)| {
            SourceLanguage::from_path(path) == Some(SourceLanguage::Nickel)
                && repo_roots.contains_key(repo)
                && !read_only_repos.contains(repo)
        })
        .map(|(key, text)| (key.clone(), text.clone()))
        .collect();
    let config = NickelExtractConfig {
        target_module: target.clone(),
        min_tokens: cli.min_tokens.unwrap_or(DEFAULT_NICKEL_MIN_TOKENS),
    };
    let nickel_plan = plan_nickel_extractions(&ncl_sources, &config);
    plan.actions.extend(nickel_plan.actions);
    plan.manual_plans.extend(nickel_plan.manual_plans);
    original_sources.extend(ncl_sources);
}

/// `--verify` runs `cargo check`, which cannot check Nickel: refuse it before anything is
/// written when a Nickel extraction targets a repository without a `Cargo.toml`.
fn check_nickel_verify(
    cli: &CliArgs,
    plan: &ExtractionPlan,
    repo_roots: &BTreeMap<String, PathBuf>,
) -> Result<(), String> {
    if cli.extract_mode != ExtractMode::Apply || cli.verify_mode != VerifyMode::CargoCheck {
        return Ok(());
    }
    let without_cargo: BTreeSet<&str> = plan
        .actions
        .iter()
        .filter(|a| a.kind == ExtractionActionKind::NickelContractExtract)
        .flat_map(|a| a.edits.iter().map(|e| e.repo.as_str()))
        .filter(|repo| {
            repo_roots
                .get(*repo)
                .is_none_or(|root| !root.join("Cargo.toml").is_file())
        })
        .collect();
    if without_cargo.is_empty() {
        return Ok(());
    }
    Err(format!(
        "--verify runs `cargo check --all-targets`, but Nickel extractions target repositories without a Cargo.toml ({}); pass a Nickel verifier instead, e.g. --verify-cmd 'nickel typecheck <file>.ncl' or --verify-cmd 'lattice import --check <workflow>.ncl'",
        without_cargo.into_iter().collect::<Vec<_>>().join(", ")
    ))
}

fn run(cli: &CliArgs) -> Result<(), String> {
    if cli.format == OutputFormat::Sarif && cli.extract_mode != ExtractMode::Off {
        return Err("--sarif cannot be combined with --extract/--apply".to_owned());
    }
    if let Some(target) = &cli.extract_nickel {
        validate_nickel_target(target).map_err(|e| format!("--extract-nickel: {e}"))?;
    }
    if let Some(jobs) = cli.jobs {
        rayon::ThreadPoolBuilder::new()
            .num_threads(jobs)
            .build_global()
            .map_err(|e| format!("failed to configure {jobs} worker threads: {e}"))?;
    }

    let file_cfg = load_file_config(cli)?;
    let Scan {
        report,
        cross_repo,
        excludes,
        repo_roots,
        dep_roots,
        read_only_repos,
        mut sources,
        language_counts,
        cargo_metadata_json,
        unit2nix_plans,
        owned_repo_roots,
    } = scan(cli, &file_cfg)?;
    let print_languages = |out: &mut std::io::StdoutLock<'_>| {
        if cli.languages.len() == 1 && cli.languages.contains(&SourceLanguage::Rust) {
            return Ok(());
        }
        render::human_language_summary(out, &cli.languages, &language_counts)
    };

    let need_unit_graph = cli.deps != DepsMode::None
        || cli.plan_shared_libs
        || cli.emit_extract_dag.is_some()
        || cli.features.cross_crate == CrossCrateMode::Enabled
        || cli.features.delegate_deps == DepDelegationMode::Enabled
        || cli.emit_cairn.is_some();
    let unit_graph = if need_unit_graph {
        Some(build_unit_graph(
            &cargo_metadata_json,
            &unit2nix_plans,
            &owned_repo_roots,
            &repo_roots,
            &excludes,
        )?)
    } else {
        None
    };

    let shared_lib_bundles = if let Some(ug) = unit_graph.as_ref()
        && (cli.plan_shared_libs
            || cli.emit_extract_dag.is_some()
            || (cli.emit_cairn.is_some() && cli.deps != DepsMode::None))
    {
        Some(plan_shared_lib_bundles(&report, &sources, ug))
    } else {
        None
    };
    let output_bundles = shared_lib_bundles
        .as_deref()
        .filter(|_| cli.plan_shared_libs);

    if let Some(out_path) = &cli.emit_mneme {
        render::emit_mneme(cli, &report, out_path)?;
    }
    if let Some(baseline_out) = &cli.save_baseline {
        let snapshot = BaselineSnapshot::from_report(&report);
        render::save_baseline(baseline_out, &snapshot)?;
    }
    if let Some(cairn_dir) = &cli.emit_cairn {
        let proposals = if let Some(ug) = unit_graph.as_ref()
            && (cli.plan_shared_libs || cli.deps != DepsMode::None)
        {
            emit_unit_graph_cairn_proposals(
                &report,
                ug,
                shared_lib_bundles.as_deref().unwrap_or(&[]),
                cli.max_cairn_proposals,
            )
        } else {
            let all_repos: BTreeSet<&str> = repo_roots.keys().map(String::as_str).collect();
            let graph = build_workspace_graph(&all_repos, &repo_roots, &excludes)?;
            emit_cairn_proposals(&report, Some(&graph), cli.max_cairn_proposals)
        };
        render::emit_cairn_dir(cairn_dir, &proposals)?;
    }
    if let Some(dag_dir) = &cli.emit_extract_dag
        && let Some(ug) = unit_graph.as_ref()
    {
        let bundles = shared_lib_bundles.as_deref().unwrap_or(&[]);
        let repo_root_strings: BTreeMap<String, String> = repo_roots
            .iter()
            .map(|(name, dir)| {
                let resolved = owned_repo_roots
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| dir.to_string_lossy().into_owned());
                (name.clone(), resolved)
            })
            .collect();
        let dag_cfg = ExtractDagConfig {
            max_bundles: cli.max_extract_bundles,
            ..Default::default()
        };
        let dag_plan =
            build_extract_dag(&report, &sources, ug, bundles, &repo_root_strings, &dag_cfg);
        render::emit_extract_dag_dir(dag_dir, &dag_plan)?;
    }

    let ratchet = if let Some(baseline_path) = &cli.baseline {
        let text = fs::read_to_string(baseline_path)
            .map_err(|e| format!("failed to read baseline {}: {e}", baseline_path.display()))?;
        let baseline = BaselineSnapshot::from_json(&text)
            .map_err(|e| format!("invalid baseline {}: {e}", baseline_path.display()))?;
        Some(diff_against_baseline(&baseline, &report, &file_cfg.ratchet))
    } else {
        None
    };

    if cli.features.explain_diffs == DiffExplanation::Hunks || cli.extract_mode != ExtractMode::Off
    {
        load_matched_dep_sources(
            &report,
            &dep_roots,
            &mut sources,
            cli.features.delegate_deps == DepDelegationMode::Enabled,
        );
    }

    let mut out = std::io::stdout().lock();
    if cli.extract_mode == ExtractMode::Off {
        match cli.format {
            OutputFormat::Sarif => render::sarif_json(&mut out, &report)?,
            OutputFormat::Json => {
                if let Some(diff) = &ratchet {
                    render::ratchet_json(&mut out, &report, diff, output_bundles)?;
                } else {
                    render::report_json(&mut out, &report, output_bundles)?;
                }
            }
            OutputFormat::Human => {
                print_languages(&mut out)?;
                render::human_scan(&mut out, &report, cross_repo)?;
                if cli.features.explain_diffs == DiffExplanation::Hunks {
                    render::human_diff_explanations(&mut out, &report, &sources)?;
                }
                render::human_workspace_placement(
                    &mut out,
                    &crate_placements(&report, &repo_roots, &excludes)?,
                )?;
                if let Some(bundles) = output_bundles {
                    render::human_shared_lib_bundles(&mut out, bundles)?;
                }
                if let Some(diff) = &ratchet {
                    render::human_ratchet(&mut out, diff)?;
                }
            }
        }
        out.flush()
            .map_err(|e| format!("failed to flush output: {e}"))?;
        if let Some(diff) = &ratchet
            && !diff.passed
        {
            return Err(format!("baseline ratchet failed: {}", diff.summary));
        }
        return Ok(());
    }

    let extract_cfg = build_extract_config(cli, read_only_repos);
    let mut manifests = BTreeMap::new();
    // Non-Rust sources stay out of the Rust-only planner and rewriter: their clones remain
    // in the report (and `--explain-diffs`) but are never auto-extracted.
    let (non_rust_sources, mut original_sources): (BTreeMap<SourceKey, String>, _) = sources
        .into_iter()
        .partition(|((_, path), _)| is_non_rust_source(path));
    if extract_cfg.cross_crate == CrossCrateExtraction::Enabled
        || extract_cfg.create_shared_crate == CreateSharedCratePolicy::Enabled
        || extract_cfg.delegate_to_deps == DepDelegationPolicy::Enabled
    {
        let walk_opts = WalkOptions {
            include_tests: false,
            excludes: excludes.clone(),
        };
        for (repo, root) in &repo_roots {
            for (rel_path, text) in walk_cargo_manifests(root, &walk_opts)? {
                let key = (repo.clone(), rel_path);
                original_sources.insert(key.clone(), text.clone());
                manifests.insert(key, text);
            }
        }
    }
    let mut plan = match cli.rust_extraction {
        RustExtraction::Planned => plan_extractions_with_unit_graph(
            &report,
            &original_sources,
            &manifests,
            unit_graph.as_ref(),
            &extract_cfg,
        ),
        RustExtraction::Skipped => ExtractionPlan {
            actions: Vec::new(),
            manual_plans: Vec::new(),
        },
    };
    label_non_rust_manual_plans(&mut plan);
    plan_nickel(
        cli,
        &non_rust_sources,
        &repo_roots,
        &extract_cfg.read_only_repos,
        &mut original_sources,
        &mut plan,
    );
    check_nickel_verify(cli, &plan, &repo_roots)?;
    let ctx = ApplyCtx {
        repo_roots: &repo_roots,
        original_sources: &original_sources,
    };
    let outcomes = execute_plan(&plan, cli.extract_mode, &cli.verify_mode, &ctx);
    let mut explained_sources = original_sources;
    explained_sources.extend(non_rust_sources);

    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --extract/--apply".to_owned());
        }
        OutputFormat::Json => render::extraction_json(
            &mut out,
            cli.extract_mode,
            &report,
            &plan,
            &outcomes,
            ratchet.as_ref(),
            output_bundles,
        )?,
        OutputFormat::Human => {
            print_languages(&mut out)?;
            render::human_scan(&mut out, &report, cross_repo)?;
            if cli.features.explain_diffs == DiffExplanation::Hunks {
                render::human_diff_explanations(&mut out, &report, &explained_sources)?;
            }
            render::human_workspace_placement(
                &mut out,
                &crate_placements(&report, &repo_roots, &excludes)?,
            )?;
            if let Some(bundles) = output_bundles {
                render::human_shared_lib_bundles(&mut out, bundles)?;
            }
            if let Some(diff) = &ratchet {
                render::human_ratchet(&mut out, diff)?;
            }
            render::human_extraction(&mut out, &plan, &outcomes, cli.extract_mode)?;
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    if let Some(err) = rollback_failure(&outcomes) {
        return Err(err);
    }
    if let Some(diff) = &ratchet
        && !diff.passed
    {
        return Err(format!("baseline ratchet failed: {}", diff.summary));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dep_module_chain_paths_includes_lib_and_every_ancestor_variant() {
        assert_eq!(dep_module_chain_paths("src/lib.rs"), vec!["src/lib.rs"]);
        assert_eq!(
            dep_module_chain_paths("src/a/b/c.rs"),
            vec![
                "src/lib.rs",
                "src/a.rs",
                "src/a/mod.rs",
                "src/a/b.rs",
                "src/a/b/mod.rs",
                "src/a/b/c.rs",
                "src/a/b/c/mod.rs",
            ]
        );
        assert_eq!(
            dep_module_chain_paths("crates/foo/src/a/b/mod.rs"),
            vec![
                "crates/foo/src/lib.rs",
                "crates/foo/src/a.rs",
                "crates/foo/src/a/mod.rs",
                "crates/foo/src/a/b.rs",
                "crates/foo/src/a/b/mod.rs",
            ]
        );
        assert!(dep_module_chain_paths("scripts/helper.py").is_empty());
        assert!(dep_module_chain_paths("build.rs").is_empty());
    }
}
