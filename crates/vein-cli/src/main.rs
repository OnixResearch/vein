//! Thin CLI adapter for `vein-core`.
//!
//! Usage:
//!   vein [--json | --sarif] [--include-same-repo | --cross-repo-only] [--lang LIST]
//!        [--deps MODE] [--dep-scope SCOPE] [--include-private-deps] [--owned-org ORG]...
//!        [--offline] [--plan-shared-libs]
//!        [--extract | --fix] [--apply] [--verify | --verify-auto | --verify-cmd CMD]
//!        [--apply-edits EDITS_JSON] [--extract-to REL_PATH]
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

mod ca_store;
mod cache;
mod cas_proof_cache;
mod cli;
mod daemon;
mod deps;
mod fixpoint;
mod git_diff;
mod guard;
mod kiln;
mod mcp;
mod pre_commit;
mod render;
mod runner;
mod triple_kernel;
mod walk;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use rayon::prelude::*;
use vein_core::algo_equiv::{
    IndexedAlgoEntry, IndexedAlgoFn, find_algorithmic_equivalences_from_groups,
    group_indexed_algo_functions, index_algo_functions_in_file,
};
use vein_core::arch_seams::{ArchAuditConfig, VendorDriftStatus, run_arch_audit};
use vein_core::cairn::{emit_cairn_proposals, emit_unit_graph_cairn_proposals};
use vein_core::config::VeinFileConfig;
use vein_core::extract::{
    AlgoConsolidateConfig, AutoParameterize, BlockExtractionPolicy, CreateSharedCratePolicy,
    CrossCrateExtraction, DEFAULT_LEAN_MIN_TOKENS, DEFAULT_NICKEL_MIN_TOKENS,
    DEFAULT_SHARED_CRATE_NAME, DepDelegationPolicy, ExtractConfig, ExtractionActionKind,
    ExtractionPlan, FileEdit, FleetLeafSource, LeanExtractConfig, ManualPlanReason,
    MethodExtraction, MirFunctionSummary, NickelExtractConfig, PrivateInlinePolicy,
    SemanticInferencePolicy, SourceKey, apply_file_edits,
    build_algo_consolidation_edits_with_witnesses, check_lean_proof_soundness_tokens,
    find_mir_equivalences, parse_mir_json, plan_algo_consolidation,
    plan_algo_consolidation_against_fleet, plan_cross_repo_nickel_extraction,
    plan_extractions_with_unit_graph, plan_lean_extractions, plan_nickel_extractions,
    render_unified_diff, sanitize_lean_ident, synthesize_compiler_lab_equiv_manifest,
    synthesize_kani_equiv_harness_from_sources, synthesize_lean_equiv_bundle, validate_lean_target,
    validate_nickel_target,
};
use vein_core::extract_dag::{ExtractDagConfig, build_extract_dag};
use vein_core::fleet_index::{FleetLeafIndex, LeafCrateInput, parse_lib_target};
use vein_core::index::{AnalysisConfig, AnalysisReport, BlockDetectionPolicy};
use vein_core::lang::lean_elab::LEAN_ELAB_DUMPER_SCRIPT;
use vein_core::mneme::{
    MnemeConsolidationOutcome, MnemeDecisionFilter, parse_mneme_decisions_json,
};
use vein_core::nickel_rust_equiv::{
    NickelContractSpec, NickelTighteningPlan, RustNickelDriftCandidate, RustNickelDriftFinding,
    build_rust_nickel_finding_with_counterexample, find_rust_nickel_candidates_from_groups,
    find_rust_nickel_candidates_from_groups_with_specs, parse_kamacite_nickel_contracts_json,
    plan_rust_nickel_tightening, plan_rust_repairs_from_nickel_drift,
    render_rust_nickel_equiv_certs_bundle, rust_nickel_probe_fingerprint,
};
use vein_core::octet_api::{
    OctetSeamCheckConfig, OctetSeamDiagnostic, check_sources_against_fleet_index,
};
use vein_core::ratchet::{
    BaselineSnapshot, LineIntegrityReport, LineIntegrityScanner,
    build_subtractive_scorecard_with_integrity, diff_against_baseline,
};
use vein_core::sarif::{
    render_algo_equiv_sarif, render_rust_nickel_drift_sarif, render_semantic_drift_sarif,
};
use vein_core::schema_drift::{
    SchemaAlignment, SchemaDriftConfig, detect_cross_language_schema_drift,
};
use vein_core::semantic_drift::{
    DriftCandidate, DriftConfidenceInput, DriftRelation, DriftSite, RustDriftRepairPlan,
    SemanticDriftConfig, SemanticDriftFinding, classify_drift_probes, drift_probe_fingerprint,
    find_semantic_drift_candidates_from_groups, is_high_confidence_drift_with_affinity,
    parse_bv_decide_counterexample, plan_semantic_drift_repairs, synthesize_full_input_witness,
    synthesize_rust_drift_repair_lean_probe,
};
use vein_core::store_promotions::build_store_promotion_manifest;
use vein_core::unit_graph::{UnitGraph, plan_shared_lib_bundles};
use vein_core::workspace::WorkspaceGraph;
use vein_core::{Analyzer, CrossRepoPolicy, SourceLanguage, SourceRole, TestPolicy};

use crate::cache::{
    CacheKey, CacheStats, CachedDriftVerdict, DepCache, DriftProbeCache, ScanCache,
};
use crate::cli::{
    BlockDetection, BlockExtractionMode, ByteSavingsMode, CacheMode, CacheOptions, CliArgs,
    CliMode, CreateSharedCrateMode, CrossCrateMode, DepDelegationMode, DiffExplanation,
    ExtractMode, FixpointMode, MethodExtractionMode, OutputFormat, ParameterizeMode,
    PrivateInlineMode, RustExtraction, SemanticMode, VerifyMode, validate_mode_flags,
};
use crate::deps::{DepDepth, DepEcosystem, DepResolveOptions, DepsMode};
use crate::fixpoint::{
    FixpointPassSummary, FixpointStatus, FixpointSummary, action_block_key, snapshot_sources_blake3,
};
use crate::render::{CratePlacements, EpistemicEmitPayload, FixpointJsonInput, LanguageCounts};
use crate::runner::{
    ActionOutcome, ActionStatus, ApplyCtx, ApplyEditsResult, ApplyEditsStatus, apply_edits_to_repo,
    execute_plan, execute_plan_with_verifier, with_verifier,
};
use crate::walk::{
    SourceFile, WalkOptions, bound_utf8_snippet, canonical_or_self, resolve_repo_name,
    resolve_repo_targets, walk_cargo_manifests, walk_dep_source_files, walk_source_files,
};

fn main() -> ExitCode {
    let raw_args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    if raw_args.get(1).is_some_and(|a| a == "mcp")
        && (raw_args.len() == 2
            || raw_args
                .get(2)
                .is_some_and(|a| a.to_string_lossy().starts_with('-')))
    {
        let mut mcp_argv = Vec::with_capacity(raw_args.len().saturating_sub(1));
        mcp_argv.push(std::ffi::OsString::from("vein mcp"));
        mcp_argv.extend(raw_args.into_iter().skip(2));
        return match mcp::run_mcp_from_args(mcp_argv) {
            Ok(()) => ExitCode::SUCCESS,
            Err(msg) => {
                eprintln!("vein mcp: {msg}");
                ExitCode::FAILURE
            }
        };
    }
    if raw_args.get(1).is_some_and(|a| a == "guard") {
        let mut guard_argv = Vec::with_capacity(raw_args.len().saturating_sub(1));
        guard_argv.push(std::ffi::OsString::from("vein guard"));
        guard_argv.extend(raw_args.into_iter().skip(2));
        return match guard::run_guard_from_args(guard_argv) {
            Ok(()) => ExitCode::SUCCESS,
            Err(msg) if msg.contains("Broken pipe") => ExitCode::SUCCESS,
            Err(msg) => {
                eprintln!("vein guard: {msg}");
                ExitCode::FAILURE
            }
        };
    }
    if raw_args.get(1).is_some_and(|a| a == "pre-commit") {
        let mut pc_argv = Vec::with_capacity(raw_args.len().saturating_sub(1));
        pc_argv.push(std::ffi::OsString::from("vein pre-commit"));
        pc_argv.extend(raw_args.into_iter().skip(2));
        return match pre_commit::run_pre_commit_from_args(pc_argv) {
            Ok(()) => ExitCode::SUCCESS,
            Err(msg) if msg.contains("Broken pipe") => ExitCode::SUCCESS,
            Err(msg) => {
                eprintln!("vein pre-commit: {msg}");
                ExitCode::FAILURE
            }
        };
    }
    if raw_args.get(1).is_some_and(|a| a == "daemon") {
        let mut daemon_argv = Vec::with_capacity(raw_args.len().saturating_sub(1));
        daemon_argv.push(std::ffi::OsString::from("vein daemon"));
        daemon_argv.extend(raw_args.into_iter().skip(2));
        return match daemon::run_daemon_from_args(daemon_argv) {
            Ok(()) => ExitCode::SUCCESS,
            Err(msg) if msg.contains("Broken pipe") => ExitCode::SUCCESS,
            Err(msg) => {
                eprintln!("vein daemon: {msg}");
                ExitCode::FAILURE
            }
        };
    }
    let cli = cli::parse_env();
    match run(&cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) if msg.contains("Broken pipe") => ExitCode::SUCCESS,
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
    /// Line-integrity and non-whitespace byte report over scanned first-party sources.
    line_integrity: LineIntegrityReport,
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

fn load_mneme_decisions(cli: &CliArgs) -> Result<Option<MnemeDecisionFilter>, String> {
    let Some(path) = &cli.mneme_decisions else {
        return Ok(None);
    };
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read Mneme decisions {}: {e}", path.display()))?;
    parse_mneme_decisions_json(&text)
        .map(Some)
        .map_err(|e| format!("invalid Mneme decisions {}: {e}", path.display()))
}

fn file_blake3_hex(path: &Path) -> Option<String> {
    let bytes = fs::read(path).ok()?;
    Some(blake3::hash(&bytes).to_hex().to_string())
}

fn json_blake3_hex(val: &serde_json::Value) -> Option<String> {
    let bytes = serde_json::to_vec(val).ok()?;
    Some(blake3::hash(&bytes).to_hex().to_string())
}

fn detect_lean_version(lean_bin: &Path) -> Option<String> {
    let out = Command::new(lean_bin).arg("--version").output().ok()?;
    let text = String::from_utf8(out.stdout).ok()?;
    let line = text.lines().next()?.trim();
    (!line.is_empty()).then(|| line.to_owned())
}

fn tally_language_counts(counts: &mut LanguageCounts, files: &[(SourceFile, SourceLanguage)]) {
    for (_, lang) in files {
        *counts.entry(*lang).or_default() += 1;
    }
}

fn apply_cli_analysis_overrides(cfg: &mut AnalysisConfig, cli: &CliArgs) -> Result<(), String> {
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
    validate_unit_interval("--min-jaccard", cfg.min_jaccard)?;
    validate_unit_interval("--min-containment", cfg.min_containment)?;
    Ok(())
}

fn reject_sarif(cli: &CliArgs, flag: &str) -> Result<(), String> {
    if cli.format == OutputFormat::Sarif {
        return Err(format!("--sarif cannot be combined with {flag}"));
    }
    Ok(())
}

fn resolve_kiln_excludes(cli: &CliArgs) -> Result<Vec<String>, String> {
    if !cli.respect_kiln_claims {
        return Ok(Vec::new());
    }
    let env_session = std::env::var("KILN_SESSION")
        .ok()
        .filter(|s| !s.trim().is_empty());
    let own_session = cli.kiln_session.as_deref().or(env_session.as_deref());
    kiln::resolve_kiln_claim_excludes(&cli.repos, own_session)
}

fn load_walk_options(
    cli: &CliArgs,
    include_tests: bool,
) -> Result<(VeinFileConfig, WalkOptions, Vec<String>), String> {
    let file_cfg = load_file_config(cli)?;
    let kiln_excludes = resolve_kiln_excludes(cli)?;
    let mut excludes = file_cfg.exclude.clone();
    excludes.extend(cli.excludes.iter().cloned());
    excludes.extend(kiln_excludes.iter().cloned());
    let walk_opts = WalkOptions {
        include_tests,
        excludes,
    };
    Ok((file_cfg, walk_opts, kiln_excludes))
}

struct WalkedRepos {
    excludes: Vec<String>,
    kiln_excludes: Vec<String>,
    repo_roots: BTreeMap<String, PathBuf>,
    owned_repo_roots: BTreeMap<String, String>,
    files: Vec<(SourceLanguage, String, String, String)>,
}

fn walk_cli_repos(
    cli: &CliArgs,
    languages: &BTreeSet<SourceLanguage>,
) -> Result<WalkedRepos, String> {
    let (_, walk_opts, kiln_excludes) = load_walk_options(cli, cli.include_tests)?;
    let repos = resolve_repo_names(&cli.repos)?;
    let mut repo_roots = BTreeMap::new();
    let mut owned_repo_roots = BTreeMap::new();
    let mut files = Vec::new();
    for (repo_name, repo_dir) in repos {
        for (file, lang) in walk_source_files(repo_dir, &walk_opts, languages)? {
            files.push((lang, repo_name.clone(), file.rel_path, file.source));
        }
        let canonical = canonical_or_self(repo_dir);
        owned_repo_roots.insert(repo_name.clone(), canonical.to_string_lossy().into_owned());
        repo_roots.insert(repo_name, repo_dir.clone());
    }
    Ok(WalkedRepos {
        excludes: walk_opts.excludes,
        kiln_excludes,
        repo_roots,
        owned_repo_roots,
        files,
    })
}

fn write_mode_report_json(
    out: &mut impl Write,
    mode: &str,
    report: serde_json::Result<serde_json::Value>,
) -> Result<(), String> {
    let report = report.map_err(|e| format!("failed to write JSON output: {e}"))?;
    let payload = serde_json::json!({
        "mode": mode,
        "report": report,
    });
    serde_json::to_writer_pretty(&mut *out, &payload)
        .map_err(|e| format!("failed to write JSON output: {e}"))?;
    writeln!(out).map_err(|e| format!("failed to write output: {e}"))
}

pub(crate) fn block_token_threshold(policy: BlockDetectionPolicy) -> Option<usize> {
    match policy {
        BlockDetectionPolicy::Disabled => None,
        BlockDetectionPolicy::Enabled { min_block_tokens } => Some(min_block_tokens),
    }
}

fn scan(cli: &CliArgs, file_cfg: &VeinFileConfig) -> Result<Scan, String> {
    scan_with_cache(cli, file_cfg, cli.cache)
}

fn scan_with_cache(
    cli: &CliArgs,
    file_cfg: &VeinFileConfig,
    cache_opts: CacheOptions,
) -> Result<Scan, String> {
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
    if cli.features.blocks == BlockDetection::SubFunctionBlocks {
        let threshold = cli.min_tokens.or(file_cfg.min_block_tokens).unwrap_or(20);
        cfg.block_detection = BlockDetectionPolicy::Enabled {
            min_block_tokens: threshold,
        };
    }
    cfg.dep_match_scope = cli.dep_scope;
    cfg.dep_public_only = cli.dep_public_only();
    apply_cli_analysis_overrides(&mut cfg, cli)?;

    let min_block_tokens = block_token_threshold(cfg.block_detection);
    let mut excludes = file_cfg.exclude.clone();
    excludes.extend(cli.excludes.iter().cloned());
    excludes.extend(resolve_kiln_excludes(cli)?);
    let walk_opts = WalkOptions {
        include_tests: cfg.test_policy != TestPolicy::ExcludeTests,
        excludes: excludes.clone(),
    };
    let capture_sources = cli.extract_mode != ExtractMode::Off
        || cli.features.explain_diffs == DiffExplanation::Hunks
        || cli.plan_shared_libs
        || cli.emit_extract_dag.is_some()
        || cli.emit_store_promotions
        || (cli.emit_cairn.is_some() && cli.deps != DepsMode::None);

    let group_by_workspace = cli.features.cross_crate == CrossCrateMode::Enabled;
    let resolved_targets = resolve_repo_targets(&cli.repos, group_by_workspace)?;
    if cli.cross_repo.is_none() && resolved_targets.len() <= 1 {
        cfg.cross_repo = CrossRepoPolicy::IncludeSameRepo;
    }
    let cache_key = CacheKey::with_blocks(cfg.min_fn_tokens, cfg.min_file_tokens, min_block_tokens);
    let ca_store_dir = ca_store::resolve_ca_store_dir(cli.ca_store.as_deref());
    let mut cache = ScanCache::open_with_ca_store(&cache_opts, cache_key, ca_store_dir.as_deref())?;
    let cross_repo = cfg.cross_repo;
    let dep_match_scope = cfg.dep_match_scope;
    let mut analyzer = Analyzer::new(cfg);
    let mut repo_roots = BTreeMap::new();
    let mut owned_repo_roots = BTreeMap::new();
    let mut dep_roots = BTreeMap::new();
    let mut read_only_repos = BTreeSet::new();
    let mut sources = BTreeMap::new();
    let mut language_counts = LanguageCounts::new();
    let mut line_scanner = LineIntegrityScanner::new(&file_cfg.ratchet);
    for target in resolved_targets {
        let mut files = Vec::new();
        for (scan_dir, rel_prefix) in &target.scan_dirs {
            for (mut file, lang) in walk_source_files(scan_dir, &walk_opts, &cli.languages)? {
                if !rel_prefix.is_empty() {
                    file.rel_path = format!("{rel_prefix}/{}", file.rel_path);
                }
                files.push((file, lang));
            }
        }
        files.sort_by(|a, b| a.0.rel_path.cmp(&b.0.rel_path));
        for (file, _) in &files {
            line_scanner.scan_source(&target.repo_name, &file.rel_path, &file.source);
        }
        cache.ingest_files(&mut analyzer, &target.repo_name, &files);
        tally_language_counts(&mut language_counts, &files);
        if capture_sources {
            for (file, _) in files {
                sources.insert((target.repo_name.clone(), file.rel_path), file.source);
            }
        }
        let canonical = canonical_or_self(&target.repo_root);
        owned_repo_roots.insert(
            target.repo_name.clone(),
            canonical.to_string_lossy().into_owned(),
        );
        repo_roots.insert(target.repo_name, target.repo_root);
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
                ..cache_opts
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
                tally_language_counts(&mut language_counts, &files);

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

    for json_path in &cli.lean_elab_json {
        let raw = fs::read_to_string(json_path).map_err(|e| {
            format!(
                "failed to read elaborated Lean JSON {}: {e}",
                json_path.display()
            )
        })?;
        let repo_label = json_path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("lean-elab");
        let count = analyzer
            .ingest_elaborated_lean_json(repo_label, &raw)
            .map_err(|e| format!("invalid elaborated Lean JSON {}: {e}", json_path.display()))?;
        *language_counts.entry(SourceLanguage::Lean).or_default() += count;
    }

    let (stats, save_error) = cache.finish_checked()?;
    if let Some(e) = save_error {
        eprintln!("vein: warning: extraction cache not saved: {e}");
    }
    if cache_opts.print_stats {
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
    let line_integrity = line_scanner.finish();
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
        line_integrity,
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
    let byte_savings = match cli.features.byte_savings {
        ByteSavingsMode::RequireShrinkage => {
            vein_core::extract::ByteSavingsPolicy::RequireShrinkage
        }
        ByteSavingsMode::AllowAdditive => vein_core::extract::ByteSavingsPolicy::AllowAdditive,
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
        byte_savings,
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

/// Plan `--extract-lean` over writable scanned `.lean` sources and merge it into `plan`,
/// adding those sources to `original_sources` so the runner checks and restores them.
/// Read-only dependency repos are strictly excluded.
fn plan_lean(
    cli: &CliArgs,
    non_rust_sources: &BTreeMap<SourceKey, String>,
    repo_roots: &BTreeMap<String, PathBuf>,
    read_only_repos: &BTreeSet<String>,
    original_sources: &mut BTreeMap<SourceKey, String>,
    plan: &mut ExtractionPlan,
) {
    let Some(target) = &cli.extract_lean else {
        return;
    };
    let lean_sources: BTreeMap<SourceKey, String> = non_rust_sources
        .iter()
        .filter(|((repo, path), _)| {
            SourceLanguage::from_path(path) == Some(SourceLanguage::Lean)
                && repo_roots.contains_key(repo)
                && !read_only_repos.contains(repo)
        })
        .map(|(key, text)| (key.clone(), text.clone()))
        .collect();
    let (parameterize, max_params) = match cli.features.parameterize {
        ParameterizeMode::Off => (false, vein_core::extract::DEFAULT_LEAN_MAX_PARAMS),
        ParameterizeMode::Enabled { max_params }
        | ParameterizeMode::WithClosures { max_params } => (true, max_params),
    };
    let config = LeanExtractConfig {
        target_module: target.clone(),
        import_module: None,
        min_tokens: cli.min_tokens.unwrap_or(DEFAULT_LEAN_MIN_TOKENS),
        parameterize,
        max_params,
    };
    let lean_plan = plan_lean_extractions(&lean_sources, &config);
    plan.actions.extend(lean_plan.actions);
    plan.manual_plans.extend(lean_plan.manual_plans);
    original_sources.extend(lean_sources);
}

struct NonCargoVerifyGuard<'a> {
    action_kind: ExtractionActionKind,
    reject_auto: bool,
    language_label: &'a str,
    guidance: &'a str,
}

fn check_non_cargo_verify(
    cli: &CliArgs,
    plan: &ExtractionPlan,
    repo_roots: &BTreeMap<String, PathBuf>,
    guard: &NonCargoVerifyGuard<'_>,
) -> Result<(), String> {
    let incompatible_verify = cli.verify_mode == VerifyMode::CargoCheck
        || (guard.reject_auto && cli.verify_mode == VerifyMode::Auto);
    if cli.extract_mode != ExtractMode::Apply || !incompatible_verify {
        return Ok(());
    }
    let without_cargo: BTreeSet<&str> = plan
        .actions
        .iter()
        .filter(|a| a.kind == guard.action_kind)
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
    let flag = if cli.verify_mode == VerifyMode::Auto {
        "--verify-auto"
    } else {
        "--verify"
    };
    Err(format!(
        "{flag} runs `cargo check --all-targets`, but {} extractions target repositories without a Cargo.toml ({}); {}",
        guard.language_label,
        without_cargo.into_iter().collect::<Vec<_>>().join(", "),
        guard.guidance,
    ))
}

const NON_CARGO_VERIFY_GUARDS: [NonCargoVerifyGuard<'static>; 2] = [
    NonCargoVerifyGuard {
        action_kind: ExtractionActionKind::NickelContractExtract,
        reject_auto: true,
        language_label: "Nickel",
        guidance: "pass a Nickel verifier instead, e.g. --verify-cmd 'nickel typecheck <file>.ncl' or --verify-cmd 'lattice import --check <workflow>.ncl'",
    },
    NonCargoVerifyGuard {
        action_kind: ExtractionActionKind::LeanSharedExtract,
        reject_auto: false,
        language_label: "Lean",
        guidance: "pass `--verify-lake`, `--verify-auto`, or `--verify-cmd 'lake build'` instead",
    },
];

/// Refuse Cargo-only verification flags before anything is written when non-Cargo
/// extractions (Nickel or Lean) target repositories without a `Cargo.toml`.
fn check_non_cargo_verifiers(
    cli: &CliArgs,
    plan: &ExtractionPlan,
    repo_roots: &BTreeMap<String, PathBuf>,
) -> Result<(), String> {
    for guard in &NON_CARGO_VERIFY_GUARDS {
        check_non_cargo_verify(cli, plan, repo_roots, guard)?;
    }
    Ok(())
}

fn render_apply_edits_human(out: &mut impl Write, result: &ApplyEditsResult) -> Result<(), String> {
    let label = match &result.status {
        ApplyEditsStatus::AppliedVerified => "applied (verified)",
        ApplyEditsStatus::AppliedUnverified => "applied (unverified)",
        ApplyEditsStatus::RolledBack(_) => "rolled-back",
        ApplyEditsStatus::Failed(_) => "failed",
        ApplyEditsStatus::RollbackFailed { .. } => "rollback-failed",
    };
    writeln!(
        out,
        "apply-edits [{}]: {} ({} file(s))",
        result.repo,
        label,
        result.files_touched.len()
    )
    .map_err(|e| format!("failed to write output: {e}"))?;
    for path in &result.files_touched {
        writeln!(out, "  - {path}").map_err(|e| format!("failed to write output: {e}"))?;
    }
    if let Some(err) = result.error_message() {
        writeln!(out, "  error: {err}").map_err(|e| format!("failed to write output: {e}"))?;
    }
    if let ApplyEditsStatus::RollbackFailed {
        unrestored_paths, ..
    } = &result.status
    {
        writeln!(out, "  unrestored: {}", unrestored_paths.join(", "))
            .map_err(|e| format!("failed to write output: {e}"))?;
    }
    Ok(())
}

fn run_apply_edits(cli: &CliArgs, edits_path: &Path) -> Result<(), String> {
    reject_sarif(cli, "--apply-edits")?;
    if cli.repos.len() != 1 {
        return Err(format!(
            "--apply-edits accepts a single target repository directory (got {})",
            cli.repos.len()
        ));
    }
    let raw = fs::read_to_string(edits_path)
        .map_err(|e| format!("failed to read edits file {}: {e}", edits_path.display()))?;
    let edits: Vec<FileEdit> = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid edits JSON {}: {e}", edits_path.display()))?;
    let repo_dir = &cli.repos[0];
    let repo_name = resolve_repo_name(repo_dir);
    let result = apply_edits_to_repo(repo_dir, &repo_name, &edits, &cli.verify_mode);

    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --apply-edits".to_owned());
        }
        OutputFormat::Json => {
            serde_json::to_writer_pretty(&mut out, &result.to_json())
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            render_apply_edits_human(&mut out, &result)?;
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;

    if !result.is_ok() {
        let msg = result
            .error_message()
            .unwrap_or("apply-edits failed")
            .to_owned();
        return Err(msg);
    }
    Ok(())
}

fn write_bytes_atomically(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory {}: {e}", parent.display()))?;
    }
    let tmp_name = format!(
        ".{}.tmp.{}",
        path.file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("fleet-index"),
        std::process::id()
    );
    let tmp_path = path.with_file_name(tmp_name);
    fs::write(&tmp_path, bytes)
        .map_err(|e| format!("failed to write temporary file {}: {e}", tmp_path.display()))?;
    if let Err(e) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "failed to rename {} to {}: {e}",
            tmp_path.display(),
            path.display()
        ));
    }
    Ok(())
}

use vein_core::fleet_index::normalize_rel_path as normalize_crate_rel_path;

fn run_build_fleet_index(cli: &CliArgs, out_path: &Path) -> Result<(), String> {
    reject_sarif(cli, "--build-fleet-index")?;
    let (file_cfg, walk_opts, _) = load_walk_options(cli, false)?;
    let mut cfg = file_cfg.apply_to_analysis_config(AnalysisConfig {
        test_policy: TestPolicy::ExcludeTests,
        ..Default::default()
    });
    if let Some(min_tokens) = cli.min_tokens {
        cfg.min_fn_tokens = min_tokens;
    }

    let scan_langs = &cli.languages;
    let repos = resolve_repo_names(&cli.repos)?;

    let mut manifests = BTreeMap::new();
    let mut repo_files: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for (repo_name, repo_dir) in &repos {
        let mfs = walk_cargo_manifests(repo_dir, &walk_opts)?;
        for (rel_path, source) in mfs {
            manifests.insert((repo_name.clone(), rel_path), source);
        }
        let files = walk_source_files(repo_dir, &walk_opts, scan_langs)?;
        let entries = repo_files.entry(repo_name.clone()).or_default();
        for (file, _) in files {
            entries.push((file.rel_path, file.source));
        }
    }

    let ws_graph = WorkspaceGraph::from_manifests(&manifests);
    // Maps `(repo, package_name)` -> `(input, expected_lib_path, has_cargo_manifest)`.
    let mut crate_inputs: BTreeMap<(String, String), (LeafCrateInput, String, bool)> =
        BTreeMap::new();
    for (repo_name, files) in repo_files {
        for (rel_path, source) in files {
            if let Some(ws_crate) = ws_graph.crate_for_file(&repo_name, &rel_path) {
                let Some(manifest_toml) =
                    manifests.get(&(repo_name.clone(), ws_crate.manifest_path.clone()))
                else {
                    continue;
                };
                let Some(lib_target) = parse_lib_target(manifest_toml, &ws_crate.name) else {
                    continue;
                };
                let crate_rel = normalize_crate_rel_path(
                    rel_path
                        .strip_prefix(&ws_crate.root_prefix)
                        .unwrap_or(&rel_path),
                );
                let key = (repo_name.clone(), ws_crate.name.clone());
                let (entry, _, _) = crate_inputs.entry(key).or_insert_with(|| {
                    (
                        LeafCrateInput {
                            crate_name: lib_target.crate_name,
                            package_name: ws_crate.name.clone(),
                            repo: repo_name.clone(),
                            files: Vec::new(),
                        },
                        lib_target.lib_path,
                        true,
                    )
                });
                entry.files.push((crate_rel, source));
            } else {
                let key = (repo_name.clone(), repo_name.clone());
                let (entry, _, _) = crate_inputs.entry(key).or_insert_with(|| {
                    (
                        LeafCrateInput {
                            crate_name: repo_name.replace('-', "_"),
                            package_name: repo_name.clone(),
                            repo: repo_name.clone(),
                            files: Vec::new(),
                        },
                        "src/lib.rs".to_owned(),
                        false,
                    )
                });
                entry
                    .files
                    .push((normalize_crate_rel_path(&rel_path), source));
            }
        }
    }

    // Only index crates that actually contain their library root (`[lib].path` or `src/lib.rs`).
    // Binary-only crates (`src/main.rs` + submodules without a library root) are skipped.
    let lib_crates: Vec<(LeafCrateInput, Option<String>)> = crate_inputs
        .into_values()
        .filter_map(|(input, lib_path, has_manifest)| {
            let has_lib_root = input.files.iter().any(|(path, _)| {
                path == &lib_path
                    || (!has_manifest && path == "lib.rs")
                    || matches!(
                        SourceLanguage::from_path(path),
                        Some(
                            SourceLanguage::Lean
                                | SourceLanguage::Nssa
                                | SourceLanguage::C
                                | SourceLanguage::Go
                        )
                    )
            });
            if !has_lib_root {
                return None;
            }
            let custom_root = (lib_path != "src/lib.rs").then_some(lib_path);
            Some((input, custom_root))
        })
        .collect();
    let inputs_with_roots: Vec<(&LeafCrateInput, Option<&str>)> = lib_crates
        .iter()
        .map(|(input, root)| (input, root.as_deref()))
        .collect();
    let mut fleet_cache = cache::FleetIndexCache::open(&cli.cache)?;
    let rust_sources: Vec<&str> = inputs_with_roots
        .iter()
        .flat_map(|(input, lib_root)| {
            input.files.iter().filter_map(move |(path, src)| {
                vein_core::fleet_index::is_library_rust_path(path, *lib_root)
                    .then_some(src.as_str())
            })
        })
        .collect();
    let min_fn_tokens = vein_core::fleet_index::effective_leaf_min_fn_tokens(&cfg);
    let min_method_tokens = vein_core::fleet_index::effective_leaf_min_method_tokens(&cfg);
    let preindexed = fleet_cache.preindex_rust_sources_parallel(
        &rust_sources,
        min_fn_tokens,
        min_method_tokens,
        cfg.shingle_width,
    );
    let mut index =
        FleetLeafIndex::build_with_preindexed_rust(&inputs_with_roots, &cfg, &preindexed);
    if let Err(err) = fleet_cache.finish() {
        eprintln!("vein: warning: {err}");
    }
    if cli.cache.print_stats {
        let stats = fleet_cache.stats();
        eprintln!(
            "fleet-index cache: {} entries, {} hits, {} misses",
            stats.entries, stats.hits, stats.misses
        );
    }
    if !cli.lean_elab_json.is_empty() {
        use vein_core::fleet_index::{
            DEFAULT_MIN_LEAF_FN_TOKENS, FleetCrateSummary, FleetLeafEntry,
        };
        use vein_core::intern::compute_shingles_tokens;
        use vein_core::lang::lean_elab::{
            ElaboratedDeclKind, ElaboratedLeanExport, extract_elaborated_lean_json,
        };
        use vein_core::{UnitKind, Visibility};

        const MAX_ELAB_SIG_VALUE_BYTES: usize = 4096;
        let min_leaf_tokens = cfg.min_fn_tokens.min(DEFAULT_MIN_LEAF_FN_TOKENS);
        let shingle_width = index.shingle_width;

        let mut elab_paths: Vec<&PathBuf> = cli.lean_elab_json.iter().collect();
        elab_paths.sort();

        let mut used_labels: BTreeMap<String, usize> = BTreeMap::new();
        for json_path in elab_paths {
            let raw = fs::read_to_string(json_path).map_err(|e| {
                format!(
                    "failed to read elaborated Lean JSON {}: {e}",
                    json_path.display()
                )
            })?;
            let export: ElaboratedLeanExport = serde_json::from_str(&raw).map_err(|e| {
                format!("invalid elaborated Lean JSON {}: {e}", json_path.display())
            })?;
            let by_path = extract_elaborated_lean_json(&raw, min_leaf_tokens).map_err(|e| {
                format!("invalid elaborated Lean JSON {}: {e}", json_path.display())
            })?;
            let base = json_path
                .file_stem()
                .and_then(|s| s.to_str())
                .filter(|s| !s.is_empty())
                .unwrap_or("lean-elab");
            let seq = used_labels.entry(base.to_owned()).or_insert(0);
            *seq += 1;
            let repo_label = if *seq == 1 {
                base.to_owned()
            } else {
                format!("{base}#{seq}")
            };
            let crate_name = repo_label.replace('-', "_");

            let mut value_exprs: BTreeMap<(String, String, usize), String> = BTreeMap::new();
            for decl in &export.decls {
                if decl.kind == ElaboratedDeclKind::Theorem
                    && let Some(val) = decl
                        .value_expr
                        .as_deref()
                        .map(str::trim)
                        .filter(|v| !v.is_empty())
                {
                    let bounded = bound_utf8_snippet(val, MAX_ELAB_SIG_VALUE_BYTES);
                    value_exprs.insert(
                        (
                            decl.path.clone(),
                            decl.name.replace('.', "::"),
                            decl.start_line.max(1),
                        ),
                        bounded,
                    );
                }
            }

            let mut added = 0usize;
            for (source_path, extraction) in by_path {
                if SourceLanguage::Lean.is_test_path(&source_path) {
                    continue;
                }
                for unit in &extraction.units {
                    let is_stmt =
                        unit.kind == UnitKind::Block && unit.symbol_name.ends_with("#statement");
                    if unit.is_test
                        || unit.visibility != Visibility::Public
                        || (!matches!(unit.kind, UnitKind::Function | UnitKind::Method) && !is_stmt)
                    {
                        continue;
                    }
                    if unit.normalized_tokens.len() < min_leaf_tokens {
                        continue;
                    }
                    let mut shingles =
                        compute_shingles_tokens(&unit.normalized_tokens, shingle_width);
                    shingles.sort_unstable();
                    shingles.dedup();
                    let fn_name = unit
                        .symbol_name
                        .rsplit("::")
                        .next()
                        .unwrap_or(&unit.symbol_name)
                        .to_owned();
                    let qualified_path = format!("{crate_name}::{}", unit.symbol_name);
                    let base_symbol = unit
                        .symbol_name
                        .strip_suffix("#statement")
                        .unwrap_or(&unit.symbol_name);
                    let signature = match value_exprs.get(&(
                        source_path.clone(),
                        base_symbol.to_owned(),
                        unit.start_line,
                    )) {
                        Some(val) => format!("lean-elab {} := {val}", unit.symbol_name),
                        None => format!("lean-elab {} ({source_path})", unit.symbol_name),
                    };
                    let param_count = unit
                        .normalized_tokens
                        .iter()
                        .filter_map(|t| t.strip_prefix('#')?.parse::<usize>().ok())
                        .max()
                        .map_or(0, |m| m + 1);
                    index.entries.push(FleetLeafEntry {
                        crate_name: crate_name.clone(),
                        package_name: repo_label.clone(),
                        repo: repo_label.clone(),
                        qualified_path,
                        fn_name,
                        signature,
                        param_count,
                        source_path: source_path.clone(),
                        start_line: unit.start_line,
                        end_line: unit.end_line,
                        token_count: unit.normalized_tokens.len(),
                        ast_hash: unit.strict_blake3.clone(),
                        literal_blind_hash: unit.literal_blake3.clone(),
                        shingles,
                        unit_kind: unit.kind,
                        algo_hash: None,
                        canonical_ir: None,
                        signature_key: None,
                        mir_hash: None,
                        mir_summary: None,
                        effect_mask: 0,
                        effect_witness: None,
                    });
                    added += 1;
                }
            }

            if let Some(existing) = index.crates.iter_mut().find(|c| {
                c.name == crate_name && c.package_name == repo_label && c.repo == repo_label
            }) {
                existing.exported_fn_count += added;
            } else {
                index.crates.push(FleetCrateSummary {
                    name: crate_name,
                    package_name: repo_label.clone(),
                    repo: repo_label,
                    exported_fn_count: added,
                    exported_type_count: 0,
                });
            }
        }

        index.crates.sort_by(|a, b| {
            (a.package_name.as_str(), a.name.as_str(), a.repo.as_str()).cmp(&(
                b.package_name.as_str(),
                b.name.as_str(),
                b.repo.as_str(),
            ))
        });
        index.entries.sort_by(|a, b| {
            (
                a.qualified_path.as_str(),
                a.package_name.as_str(),
                a.source_path.as_str(),
                a.start_line,
                a.end_line,
                a.ast_hash.as_str(),
            )
                .cmp(&(
                    b.qualified_path.as_str(),
                    b.package_name.as_str(),
                    b.source_path.as_str(),
                    b.start_line,
                    b.end_line,
                    b.ast_hash.as_str(),
                ))
        });
        index.entries.dedup_by(|a, b| {
            a.qualified_path == b.qualified_path
                && a.package_name == b.package_name
                && a.source_path == b.source_path
                && a.start_line == b.start_line
                && a.end_line == b.end_line
                && a.ast_hash == b.ast_hash
        });
        let mut counts: BTreeMap<(String, String, String), usize> = BTreeMap::new();
        for entry in &index.entries {
            *counts
                .entry((
                    entry.package_name.clone(),
                    entry.crate_name.clone(),
                    entry.repo.clone(),
                ))
                .or_default() += 1;
        }
        for summary in &mut index.crates {
            summary.exported_fn_count = counts
                .get(&(
                    summary.package_name.clone(),
                    summary.name.clone(),
                    summary.repo.clone(),
                ))
                .copied()
                .unwrap_or(0);
        }
        index.rebuild_lookup_tables();
    }
    if !cli.mir_manifests.is_empty() {
        let mut manifest_paths: Vec<&PathBuf> = cli.mir_manifests.iter().collect();
        manifest_paths.sort();
        for manifest_path in manifest_paths {
            let raw = fs::read_to_string(manifest_path).map_err(|e| {
                format!(
                    "failed to read MIR manifest {}: {e}",
                    manifest_path.display()
                )
            })?;
            vein_core::enrich_fleet_index_with_mir_manifest(&mut index, &raw).map_err(|e| {
                format!(
                    "failed to apply MIR manifest {}: {e}",
                    manifest_path.display()
                )
            })?;
        }
    }
    let bytes = index.to_json_bytes()?;
    write_bytes_atomically(out_path, &bytes)?;
    if let Some(ca_dir) = ca_store::resolve_ca_store_dir(cli.ca_store.as_deref()) {
        let store = ca_store::CaDiskStore::open(ca_dir)?;
        store.put_artifact_ref(
            vein_core::CaArtifactKind::FleetIndex,
            vein_core::CaArtifactKind::FleetIndex.default_artifact_schema(),
            &bytes,
        )?;
    }
    if cli.emit_mneme.is_some() || cli.emit_mneme_miner.is_some() {
        render::emit_mneme_epistemic_outputs(
            cli,
            &EpistemicEmitPayload {
                fleet_index: Some(&index),
                ..Default::default()
            },
        )?;
    }

    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --build-fleet-index".to_owned());
        }
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "mode": "build-fleet-index",
                "output": out_path.display().to_string(),
                "schema_version": index.schema_version,
                "crates": index.crates.len(),
                "functions": index.entries.len(),
                "types": index.type_entries.len(),
            });
            serde_json::to_writer_pretty(&mut out, &payload)
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            writeln!(
                out,
                "fleet-index: indexed {} crate(s), {} public fn(s), {} public type(s) -> {}",
                index.crates.len(),
                index.entries.len(),
                index.type_entries.len(),
                out_path.display()
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    Ok(())
}

fn render_fleet_diagnostics_human(
    out: &mut impl Write,
    index_path: &Path,
    diagnostics: &[OctetSeamDiagnostic],
) -> Result<(), String> {
    if diagnostics.is_empty() {
        writeln!(
            out,
            "fleet-index [{}]: clean (0 leaf-crate duplicates)",
            index_path.display()
        )
        .map_err(|e| format!("failed to write output: {e}"))?;
        return Ok(());
    }
    writeln!(
        out,
        "fleet-index [{}]: {} leaf-crate duplicate(s) found",
        index_path.display(),
        diagnostics.len()
    )
    .map_err(|e| format!("failed to write output: {e}"))?;
    for diag in diagnostics {
        writeln!(
            out,
            "  {}/{}:{} [{}] {}: {}",
            diag.repo, diag.path, diag.start_line, diag.rule_id, diag.symbol, diag.message
        )
        .map_err(|e| format!("failed to write output: {e}"))?;
    }
    Ok(())
}

fn run_check_fleet_index(cli: &CliArgs, index_path: &Path) -> Result<(), String> {
    reject_sarif(cli, "--fleet-index")?;
    let raw = fs::read(index_path)
        .map_err(|e| format!("failed to read fleet index {}: {e}", index_path.display()))?;
    let index = FleetLeafIndex::from_json_bytes(&raw)
        .map_err(|e| format!("invalid fleet index {}: {e}", index_path.display()))?;

    let file_cfg = load_file_config(cli)?;
    let mut analysis = file_cfg.apply_to_analysis_config(AnalysisConfig {
        test_policy: if cli.include_tests {
            TestPolicy::IncludeTests
        } else {
            TestPolicy::ExcludeTests
        },
        min_jaccard: cli.min_jaccard,
        min_containment: cli.min_containment,
        max_matches: cli.max_matches,
        ..Default::default()
    });
    apply_cli_analysis_overrides(&mut analysis, cli)?;

    let mut excludes = file_cfg.exclude.clone();
    excludes.extend(cli.excludes.iter().cloned());
    let walk_opts = WalkOptions {
        include_tests: analysis.test_policy != TestPolicy::ExcludeTests,
        excludes,
    };
    let repos = resolve_repo_names(&cli.repos)?;
    let mut sources = Vec::new();
    for (repo_name, repo_dir) in &repos {
        let files = walk_source_files(repo_dir, &walk_opts, &cli.languages)?;
        for (file, _) in files {
            sources.push((repo_name.clone(), file.rel_path, file.source));
        }
    }

    let check_cfg = OctetSeamCheckConfig {
        analysis,
        include_type_shapes: true,
        ..OctetSeamCheckConfig::default()
    };
    let diagnostics = check_sources_against_fleet_index(&sources, &index, &check_cfg);

    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --fleet-index".to_owned());
        }
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "mode": "fleet-index",
                "index": index_path.display().to_string(),
                "diagnostic_count": diagnostics.len(),
                "diagnostics": diagnostics,
            });
            serde_json::to_writer_pretty(&mut out, &payload)
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            render_fleet_diagnostics_human(&mut out, index_path, &diagnostics)?;
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;

    if cli.fail_on_fleet_seams && !diagnostics.is_empty() {
        return Err(format!(
            "found {} duplicate(s) of indexed fleet leaf-crate helpers",
            diagnostics.len()
        ));
    }
    Ok(())
}

fn run_emit_nickel_contracts(cli: &CliArgs, out_dir: &Path) -> Result<(), String> {
    reject_sarif(cli, "--emit-nickel-contracts")?;
    let nickel_only = BTreeSet::from([SourceLanguage::Nickel]);
    let walked = walk_cli_repos(cli, &nickel_only)?;
    let sources: BTreeMap<SourceKey, String> = walked
        .files
        .into_iter()
        .map(|(_, repo, path, src)| ((repo, path), src))
        .collect();

    let shared_module_path = "contracts/shared.ncl";
    let plan = plan_cross_repo_nickel_extraction(&sources, shared_module_path, |_repo, _path| {
        shared_module_path.to_owned()
    });

    if !plan.exported_bindings.is_empty() {
        write_bytes_atomically(
            &out_dir.join(shared_module_path),
            plan.shared_module_source.as_bytes(),
        )?;
    }
    for (repo, edits) in &plan.consumer_edits {
        if repo.is_empty()
            || repo == "."
            || repo == ".."
            || repo.contains('/')
            || repo.contains('\\')
        {
            return Err(format!(
                "unsafe repository name `{repo}` in Nickel contract plan"
            ));
        }
        let consumer_dir = out_dir.join("consumers").join(repo);
        let edits_bytes = serde_json::to_vec_pretty(edits)
            .map_err(|e| format!("failed to serialize Nickel edits for {repo}: {e}"))?;
        write_bytes_atomically(&consumer_dir.join("edits.json"), &edits_bytes)?;

        let mut by_file: BTreeMap<&str, Vec<&FileEdit>> = BTreeMap::new();
        for edit in edits {
            by_file.entry(edit.path.as_str()).or_default().push(edit);
        }
        let mut combined_diff = String::new();
        for (rel_path, file_edits) in by_file {
            if let Some(orig) = sources.get(&(repo.clone(), rel_path.to_owned()))
                && let Ok(updated) = apply_file_edits(Some(orig.as_str()), &file_edits)
            {
                combined_diff.push_str(&render_unified_diff(rel_path, orig, &updated));
            }
        }
        write_bytes_atomically(&consumer_dir.join("changes.diff"), combined_diff.as_bytes())?;
    }
    let manifest = serde_json::json!({
        "mode": "emit-nickel-contracts",
        "output_dir": out_dir.display().to_string(),
        "shared_module_path": plan.shared_module_path,
        "exported_bindings": plan.exported_bindings,
        "consumer_repos": plan.consumer_edits.keys().collect::<Vec<_>>(),
        "consumer_edit_count": plan.consumer_edits.values().map(Vec::len).sum::<usize>(),
        "manual_sites": plan.manual_sites,
    });
    let manifest_bytes = serde_json::to_vec_pretty(&manifest)
        .map_err(|e| format!("failed to serialize Nickel contract manifest: {e}"))?;
    write_bytes_atomically(&out_dir.join("manifest.json"), &manifest_bytes)?;

    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --emit-nickel-contracts".to_owned());
        }
        OutputFormat::Json => {
            serde_json::to_writer_pretty(&mut out, &manifest)
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            writeln!(
                out,
                "nickel-contracts: exported {} binding(s) across {} consumer repo(s) ({} edit(s), {} manual site(s)) -> {}",
                plan.exported_bindings.len(),
                plan.consumer_edits.len(),
                plan.consumer_edits.values().map(Vec::len).sum::<usize>(),
                plan.manual_sites.len(),
                out_dir.display()
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            if !plan.exported_bindings.is_empty() {
                writeln!(out, "  bindings: {}", plan.exported_bindings.join(", "))
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    Ok(())
}

fn run_verify_triple_kernel(cli: &CliArgs) -> Result<(), String> {
    reject_sarif(cli, "--verify-triple-kernel")?;
    let (_, walk_opts, _) = load_walk_options(cli, false)?;
    let lean_only = BTreeSet::from([SourceLanguage::Lean]);
    let mut targets: Vec<(PathBuf, PathBuf)> = Vec::new();
    for entry in &cli.repos {
        if entry.is_file() {
            let root = entry
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf();
            targets.push((root, entry.clone()));
        } else if entry.is_dir() {
            let walked = walk_source_files(entry, &walk_opts, &lean_only)?;
            for (file, _) in walked {
                if !cli.include_tests && SourceLanguage::Lean.is_test_path(&file.rel_path) {
                    continue;
                }
                targets.push((entry.clone(), entry.join(&file.rel_path)));
            }
        } else {
            return Err(format!(
                "--verify-triple-kernel path does not exist: {}",
                entry.display()
            ));
        }
    }
    let policy = vein_core::TripleKernelPolicy::default();
    let report = triple_kernel::verify_lean_files_triple_kernel(&targets, &policy)?;
    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --verify-triple-kernel".to_owned());
        }
        OutputFormat::Json => {
            write_mode_report_json(
                &mut out,
                "verify-triple-kernel",
                serde_json::to_value(&report),
            )?;
        }
        OutputFormat::Human => {
            writeln!(
                out,
                "verify-triple-kernel ({}): {} module(s) checked ({} passed, {} failed)",
                report.trust_model,
                report.modules_checked,
                report.modules_passed,
                report.modules_failed
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            for m in &report.modules {
                if m.passed {
                    writeln!(
                        out,
                        "  PASS {} (nanoda={} @ 8 MiB, con-ron={}, paranoid=ok, axioms=[{}])",
                        m.module_name,
                        m.nanoda_declarations_checked,
                        m.con_ron_declarations_checked,
                        m.axioms.iter().cloned().collect::<Vec<_>>().join(", ")
                    )
                    .map_err(|e| format!("failed to write output: {e}"))?;
                } else {
                    writeln!(
                        out,
                        "  FAIL {}: {}",
                        m.module_name,
                        m.error.as_deref().unwrap_or("unknown failure")
                    )
                    .map_err(|e| format!("failed to write output: {e}"))?;
                }
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    if report.modules_failed > 0 {
        let first_err = report
            .modules
            .iter()
            .find(|m| !m.passed)
            .and_then(|m| m.error.as_deref())
            .unwrap_or("triple-kernel verification failed");
        return Err(format!(
            "triple-kernel verification failed for {} of {} module(s): {first_err}",
            report.modules_failed, report.modules_checked
        ));
    }
    Ok(())
}

fn run_check_schema_drift(cli: &CliArgs) -> Result<(), String> {
    reject_sarif(cli, "--check-schema-drift")?;
    let langs = BTreeSet::from([
        SourceLanguage::Rust,
        SourceLanguage::Nickel,
        SourceLanguage::TypeScript,
        SourceLanguage::Lean,
        SourceLanguage::Nssa,
        SourceLanguage::C,
        SourceLanguage::Go,
        SourceLanguage::Python,
    ]);
    let walked = walk_cli_repos(cli, &langs)?;
    let report = detect_cross_language_schema_drift(&walked.files, &SchemaDriftConfig::default());
    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --check-schema-drift".to_owned());
        }
        OutputFormat::Json => {
            write_mode_report_json(&mut out, "schema-drift", serde_json::to_value(&report))?;
        }
        OutputFormat::Human => {
            writeln!(
                out,
                "schema-drift: {} schema(s) extracted, {} cross-language group(s) ({} aligned, {} drifted)",
                report.schemas_extracted,
                report.cross_language_groups,
                report.aligned_groups,
                report.drifted_groups
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            for group in &report.groups {
                if group.alignment != SchemaAlignment::Drifted {
                    continue;
                }
                writeln!(
                    out,
                    "  DRIFT {} (canonical: {:?} {}/{}:{})",
                    group.schema_name,
                    group.canonical_source.language,
                    group.canonical_source.repo,
                    group.canonical_source.path,
                    group.canonical_source.line
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
                for var in &group.variants {
                    if var.missing_fields.is_empty()
                        && var.extra_fields.is_empty()
                        && var.type_mismatches.is_empty()
                    {
                        continue;
                    }
                    writeln!(
                        out,
                        "    vs {:?} {}/{}:{} — missing=[{}] extra=[{}] mismatches={}",
                        var.language,
                        var.repo,
                        var.path,
                        var.line,
                        var.missing_fields.join(", "),
                        var.extra_fields.join(", "),
                        var.type_mismatches.len()
                    )
                    .map_err(|e| format!("failed to write output: {e}"))?;
                }
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    if cli.fail_on_schema_drift && report.drifted_groups > 0 {
        return Err(format!(
            "found {} cross-language drifted schema group(s)",
            report.drifted_groups
        ));
    }
    Ok(())
}

fn run_audit_arch(cli: &CliArgs) -> Result<(), String> {
    reject_sarif(cli, "--audit-arch")?;
    let rust_only = BTreeSet::from([SourceLanguage::Rust]);
    let walked = walk_cli_repos(cli, &rust_only)?;
    let sources: BTreeMap<SourceKey, String> = walked
        .files
        .into_iter()
        .map(|(_, repo, path, src)| ((repo, path), src))
        .collect();
    let repo_roots = walked.repo_roots;
    let owned_repo_roots = walked.owned_repo_roots;
    let excludes = walked.excludes;

    let unit_graph = if cli.deps != DepsMode::None {
        let repo_pairs: Vec<(String, PathBuf)> = repo_roots
            .iter()
            .map(|(n, d)| (n.clone(), d.clone()))
            .collect();
        let resolved = deps::resolve_dependencies(
            &repo_pairs,
            &DepResolveOptions {
                mode: cli.deps,
                offline: cli.offline,
                require_locked: false,
                owned_orgs: cli.owned_orgs.clone(),
                languages: BTreeSet::from([SourceLanguage::Rust]),
            },
        )?;
        Some(build_unit_graph(
            &resolved.cargo_metadata_json,
            &resolved.unit2nix_plans,
            &owned_repo_roots,
            &repo_roots,
            &excludes,
        )?)
    } else {
        None
    };

    let report = run_arch_audit(&sources, unit_graph.as_ref(), &ArchAuditConfig::default());
    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --audit-arch".to_owned());
        }
        OutputFormat::Json => {
            write_mode_report_json(&mut out, "audit-arch", serde_json::to_value(&report))?;
        }
        OutputFormat::Human => {
            let diverged = report
                .vendor_drifts
                .iter()
                .filter(|d| d.status == VendorDriftStatus::Diverged)
                .count();
            writeln!(
                out,
                "arch-audit: {} fat dep edge(s), {} FCIS pure-core candidate(s), {} vendor subtree(s) ({} diverged)",
                report.fat_dep_edges.len(),
                report.pure_core_candidates.len(),
                report.vendor_drifts.len(),
                diverged
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            for edge in report.fat_dep_edges.iter().take(15) {
                writeln!(
                    out,
                    "  [fat-edge] {}/{} -> {} ({} transitive deps, uses {} symbol(s): {})",
                    edge.consumer_repo,
                    edge.consumer_crate,
                    edge.heavy_dep_crate,
                    edge.heavy_dep_transitive_count,
                    edge.used_symbols.len(),
                    edge.used_symbols.join(", ")
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
            }
            for cand in report.pure_core_candidates.iter().take(15) {
                writeln!(
                    out,
                    "  [pure-core] {}/{} -> {} ({} pure file(s), {} fn(s), {} LOC vs {} I/O file(s))",
                    cand.repo,
                    cand.crate_dir,
                    cand.suggested_core_crate,
                    cand.pure_file_count,
                    cand.pure_fn_count,
                    cand.pure_lines,
                    cand.io_file_count
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
            }
            for drift in report
                .vendor_drifts
                .iter()
                .filter(|d| d.status == VendorDriftStatus::Diverged)
                .take(15)
            {
                writeln!(
                    out,
                    "  [vendor-drift] {}/{} vs {} ({:.0}% drift: {} modified, {} vendor-only, {} upstream-only)",
                    drift.consumer_repo,
                    drift.vendor_prefix,
                    drift.reference_repo,
                    drift.drift_ratio * 100.0,
                    drift.modified_files.len(),
                    drift.vendor_only_files.len(),
                    drift.upstream_only_files.len()
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    Ok(())
}

pub(crate) fn resolve_lean_binary() -> Result<PathBuf, String> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("lean");
            if candidate.is_file() {
                return Ok(candidate);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let elan_lean = PathBuf::from(home).join(".elan/bin/lean");
        if elan_lean.is_file() {
            return Ok(elan_lean);
        }
    }
    Err("Lean 4 binary `lean` not found in PATH or $HOME/.elan/bin/lean".to_owned())
}

fn verify_emitted_lean_file(lean_bin: &Path, lean_path: &Path) -> Result<(), String> {
    let on_disk = fs::read_to_string(lean_path)
        .map_err(|e| format!("failed to read {}: {e}", lean_path.display()))?;
    check_lean_proof_soundness_tokens(&on_disk)?;
    let output = Command::new(lean_bin)
        .arg(lean_path)
        .output()
        .map_err(|e| format!("failed to execute {}: {e}", lean_bin.display()))?;
    if output.status.success() {
        Ok(())
    } else {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        let stdout = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        let detail = match (stderr.is_empty(), stdout.is_empty()) {
            (false, true) => stderr,
            (true, false) => stdout,
            (false, false) => format!("{stderr}\n{stdout}"),
            (true, true) => format!("exit status {}", output.status),
        };
        Err(detail)
    }
}

fn run_lean_probe_source(lean_bin: &Path, lean_src: &str, tag: &str) -> (bool, String) {
    if let Err(err) = check_lean_proof_soundness_tokens(lean_src) {
        return (false, err);
    }
    static PROBE_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let seq = PROBE_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!(
        "vein-lean-probe-{tag}-{}-{seq}.lean",
        std::process::id()
    ));
    if let Err(e) = fs::write(&tmp, lean_src) {
        return (false, format!("failed to write temp Lean probe: {e}"));
    }
    let output = Command::new(lean_bin).arg(&tmp).output();
    let _ = fs::remove_file(&tmp);
    match output {
        Ok(out) => {
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            let combined = format!("{stdout}\n{stderr}");
            (out.status.success(), combined)
        }
        Err(e) => (false, format!("failed to execute lean: {e}")),
    }
}

struct DriftProbeOutcome {
    findings: Vec<SemanticDriftFinding>,
    cache_hits: usize,
    cache_misses: usize,
}

fn probe_semantic_drift_candidates(
    lean_bin: &Path,
    candidates: &[DriftCandidate],
    cache_opts: &CacheOptions,
    include_cross_domain: bool,
) -> Result<DriftProbeOutcome, String> {
    let mut probe_cache = DriftProbeCache::open(cache_opts)?;
    let fingerprints: Vec<String> = candidates.iter().map(drift_probe_fingerprint).collect();

    let mut cached_verdicts: Vec<Option<CachedDriftVerdict>> = vec![None; candidates.len()];
    let mut miss_indices: Vec<usize> = Vec::new();
    let mut cache_hits = 0usize;
    for (idx, fp) in fingerprints.iter().enumerate() {
        if let Some(verdict) = probe_cache.get(fp) {
            cached_verdicts[idx] = Some(verdict.clone());
            cache_hits += 1;
        } else {
            miss_indices.push(idx);
        }
    }
    let cache_misses = miss_indices.len();

    let fresh_verdicts: Vec<(usize, CachedDriftVerdict)> = miss_indices
        .par_iter()
        .map(|&idx| {
            let cand = &candidates[idx];
            let (equiv_ok, _) =
                run_lean_probe_source(lean_bin, &cand.equiv_probe_lean, &format!("eq-{idx}"));
            if equiv_ok {
                return (
                    idx,
                    CachedDriftVerdict {
                        equiv_ok: true,
                        left_implies_right: true,
                        right_implies_left: true,
                        counterexample: None,
                    },
                );
            }
            let left_implies_right = cand
                .left_implies_right_lean
                .as_deref()
                .is_some_and(|src| run_lean_probe_source(lean_bin, src, &format!("lr-{idx}")).0);
            let right_implies_left = cand
                .right_implies_left_lean
                .as_deref()
                .is_some_and(|src| run_lean_probe_source(lean_bin, src, &format!("rl-{idx}")).0);
            let counterexample = cand.pointwise_cex_lean.as_deref().and_then(|src| {
                let (ok, out) = run_lean_probe_source(lean_bin, src, &format!("cex-{idx}"));
                if ok {
                    None
                } else {
                    parse_bv_decide_counterexample(&out)
                }
            });
            (
                idx,
                CachedDriftVerdict {
                    equiv_ok: false,
                    left_implies_right,
                    right_implies_left,
                    counterexample,
                },
            )
        })
        .collect();

    for (idx, verdict) in fresh_verdicts {
        probe_cache.insert(fingerprints[idx].clone(), verdict.clone());
        cached_verdicts[idx] = Some(verdict);
    }
    if let Err(err) = probe_cache.finish() {
        eprintln!("vein: warning: failed to save drift probe cache: {err}");
    }

    let mut findings: Vec<SemanticDriftFinding> = candidates
        .iter()
        .zip(cached_verdicts)
        .filter_map(|(cand, verdict_opt)| {
            let verdict = verdict_opt?;
            if verdict.equiv_ok {
                return None;
            }
            let relation = classify_drift_probes(
                false,
                verdict.left_implies_right,
                verdict.right_implies_left,
            );
            let counterexample = verdict.counterexample;
            let full_input_witness = synthesize_full_input_witness(
                &cand.canonical_ir,
                &cand.drift_ir,
                counterexample.as_deref(),
            );
            let effective_witness = counterexample.as_deref().or(full_input_witness.as_deref());
            let high_confidence = is_high_confidence_drift_with_affinity(&DriftConfidenceInput {
                relation,
                canonical_ir: &cand.canonical_ir,
                drift_ir: &cand.drift_ir,
                shared_names: &cand.shared_names,
                canonical_sites: &cand.canonical_sites,
                drift_sites: &cand.drift_sites,
                counterexample: effective_witness,
                include_cross_domain,
            });

            Some(SemanticDriftFinding {
                canonical_algo_hash: cand.canonical_algo_hash.clone(),
                drift_algo_hash: cand.drift_algo_hash.clone(),
                relation,
                signature_key: cand.signature_key.clone(),
                shared_names: cand.shared_names.clone(),
                token_similarity: cand.token_similarity,
                canonical_ir: cand.canonical_ir.clone(),
                drift_ir: cand.drift_ir.clone(),
                canonical_sites: cand.canonical_sites.clone(),
                drift_sites: cand.drift_sites.clone(),
                counterexample,
                full_input_witness,
                high_confidence,
            })
        })
        .collect();

    findings.sort_by(|a, b| {
        let rank = |r: DriftRelation| match r {
            DriftRelation::StrictlyWeaker => 0u8,
            DriftRelation::Incomparable => 1u8,
            DriftRelation::StrictlyStronger => 2u8,
            DriftRelation::ProvenEquivalent => 3u8,
        };
        (
            !a.high_confidence,
            rank(a.relation),
            a.shared_names.is_empty(),
            std::cmp::Reverse(a.canonical_sites.len()),
            std::cmp::Reverse(a.drift_sites.len()),
            a.canonical_sites.first(),
            a.drift_sites.first(),
        )
            .cmp(&(
                !b.high_confidence,
                rank(b.relation),
                b.shared_names.is_empty(),
                std::cmp::Reverse(b.canonical_sites.len()),
                std::cmp::Reverse(b.drift_sites.len()),
                b.canonical_sites.first(),
                b.drift_sites.first(),
            ))
    });
    Ok(DriftProbeOutcome {
        findings,
        cache_hits,
        cache_misses,
    })
}

type RepoDiffRanges = BTreeMap<String, BTreeMap<String, Vec<(usize, usize)>>>;

fn resolve_diff_ranges_by_repo(
    cli: &CliArgs,
    repo_roots: &BTreeMap<String, PathBuf>,
) -> Result<Option<RepoDiffRanges>, String> {
    let Some(base) = cli.diff_base.as_deref() else {
        return Ok(None);
    };
    let mut by_repo = BTreeMap::new();
    for (repo_name, repo_dir) in repo_roots {
        let ranges = git_diff::resolve_git_diff_ranges(repo_dir, base)?;
        by_repo.insert(repo_name.clone(), ranges);
    }
    Ok(Some(by_repo))
}

fn site_matches_diff_filter(
    diff_ranges: Option<&RepoDiffRanges>,
    repo: &str,
    path: &str,
    line: usize,
) -> bool {
    let Some(by_repo) = diff_ranges else {
        return true;
    };
    by_repo
        .get(repo)
        .is_some_and(|ranges| git_diff::site_in_diff(ranges, path, line, 40))
}

fn site_range_matches_diff_filter(
    diff_ranges: &RepoDiffRanges,
    repo: &str,
    path: &str,
    start_line: usize,
    end_line: usize,
) -> bool {
    diff_ranges
        .get(repo)
        .is_some_and(|ranges| git_diff::range_in_diff(ranges, path, start_line, end_line))
}

fn filter_report_by_diff(report: &mut AnalysisReport, diff_ranges: &RepoDiffRanges) {
    report.matches.retain(|m| {
        site_range_matches_diff_filter(
            diff_ranges,
            &m.left.repo,
            &m.left.path,
            m.left.start_line,
            m.left.end_line,
        ) || site_range_matches_diff_filter(
            diff_ranges,
            &m.right.repo,
            &m.right.path,
            m.right.start_line,
            m.right.end_line,
        )
    });
    report.clusters.retain(|c| {
        c.members.iter().any(|m| {
            site_range_matches_diff_filter(diff_ranges, &m.repo, &m.path, m.start_line, m.end_line)
        })
    });
    report.structural_type_clusters.retain(|tc| {
        tc.members
            .iter()
            .any(|m| site_matches_diff_filter(Some(diff_ranges), &m.repo, &m.path, m.line))
    });
}

fn resolve_external_tool(name: &str, fallback_target_rels: &[&str]) -> Option<PathBuf> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join(name);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let home_dir = PathBuf::from(home);
        for rel in [format!(".local/bin/{name}"), format!(".cargo/bin/{name}")] {
            let candidate = home_dir.join(rel);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
        for rel in fallback_target_rels {
            let candidate = home_dir.join(rel);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    None
}

fn resolve_compiler_lab() -> Option<PathBuf> {
    resolve_external_tool(
        "compiler-lab",
        &[
            ".cache/compiler-lab-target-w41/debug/compiler-lab",
            ".cache/compiler-lab-target-w38/debug/compiler-lab",
            ".cache/compiler-lab-target-w23/debug/compiler-lab",
        ],
    )
}

fn resolve_kamacite_validate() -> Option<PathBuf> {
    resolve_external_tool(
        "kamacite-validate",
        &[
            ".cache/kamacite-target-w41/debug/kamacite-validate",
            ".cache/kamacite-target-w38/debug/kamacite-validate",
            ".cache/kamacite-target-w23/debug/kamacite-validate",
        ],
    )
    .or_else(|| {
        resolve_external_tool(
            "kamacite",
            &[
                ".cache/kamacite-target-w41/debug/kamacite",
                ".cache/kamacite-target-w38/debug/kamacite",
                ".cache/kamacite-target-w23/debug/kamacite",
            ],
        )
    })
}

fn resolve_nickel_binary() -> Option<PathBuf> {
    resolve_external_tool("nickel", &[])
}

fn run_compiler_lab_audit_single(
    clab: &Path,
    cert_abs: &Path,
) -> Result<serde_json::Value, String> {
    static AUDIT_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let seq = AUDIT_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp_out =
        std::env::temp_dir().join(format!("vein-clab-audit-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_out);
    let out = Command::new(clab)
        .args(["validate", "vein-equiv", "--cert"])
        .arg(cert_abs)
        .arg("--out")
        .arg(&tmp_out)
        .arg("--json")
        .output()
        .map_err(|e| format!("failed to run {}: {e}", clab.display()))?;
    let _ = fs::remove_dir_all(&tmp_out);
    if let Ok(report) = serde_json::from_slice::<serde_json::Value>(&out.stdout) {
        return Ok(report);
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    Err(format!(
        "compiler-lab validate vein-equiv failed ({}): {} {}",
        out.status,
        stderr.trim(),
        stdout.trim()
    ))
}

fn run_compiler_lab_serve_batch(certs: &[&Path]) -> Result<Vec<serde_json::Value>, String> {
    if certs.is_empty() {
        return Ok(Vec::new());
    }
    let clab = resolve_compiler_lab().ok_or_else(|| {
        "`compiler-lab` binary not found in PATH or ~/.local/bin for --verify-compiler-lab"
            .to_owned()
    })?;
    static SERVE_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let seq = SERVE_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp_out =
        std::env::temp_dir().join(format!("vein-clab-serve-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_out);

    let mut child = Command::new(&clab)
        .args(["validate", "vein-equiv", "--serve", "--out"])
        .arg(&tmp_out)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn {} --serve: {e}", clab.display()))?;

    let mut stdin = child
        .stdin
        .take()
        .ok_or_else(|| "compiler-lab --serve stdin pipe unavailable".to_owned())?;
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| "compiler-lab --serve stdout pipe unavailable".to_owned())?;
    let mut stderr_pipe = child.stderr.take();
    let mut reader = BufReader::new(stdout);

    let mut reports = Vec::with_capacity(certs.len());
    let mut serve_unsupported = false;

    for (idx, cert) in certs.iter().enumerate() {
        let req = serde_json::json!({
            "cert_path": cert.to_string_lossy(),
        });
        let req_line = serde_json::to_string(&req)
            .map_err(|e| format!("failed to serialize --serve request: {e}"))?;
        if let Err(write_err) = writeln!(stdin, "{req_line}").and_then(|()| stdin.flush()) {
            if idx == 0 {
                serve_unsupported = true;
                break;
            }
            let _ = child.kill();
            let _ = child.wait();
            let _ = fs::remove_dir_all(&tmp_out);
            return Err(format!(
                "failed writing request to compiler-lab --serve: {write_err}"
            ));
        }

        let mut line = String::new();
        let n = reader.read_line(&mut line).map_err(|e| {
            let _ = child.kill();
            let _ = child.wait();
            let _ = fs::remove_dir_all(&tmp_out);
            format!("failed reading response from compiler-lab --serve: {e}")
        })?;
        if n == 0 {
            if idx == 0 {
                serve_unsupported = true;
                break;
            }
            let _ = child.wait();
            let _ = fs::remove_dir_all(&tmp_out);
            return Err(format!(
                "compiler-lab --serve closed stdout early after {idx}/{} certs",
                certs.len()
            ));
        }
        let report: serde_json::Value = serde_json::from_str(line.trim()).map_err(|e| {
            let _ = child.kill();
            let _ = child.wait();
            let _ = fs::remove_dir_all(&tmp_out);
            format!(
                "invalid JSONL response from compiler-lab --serve: {e} (line: {})",
                line.trim()
            )
        })?;
        reports.push(report);
    }

    drop(stdin);
    let status = child
        .wait()
        .map_err(|e| format!("failed waiting for compiler-lab --serve: {e}"))?;
    let mut stderr_buf = String::new();
    if let Some(mut err_pipe) = stderr_pipe.take() {
        let _ = err_pipe.read_to_string(&mut stderr_buf);
    }
    let _ = fs::remove_dir_all(&tmp_out);

    if serve_unsupported {
        let lower = stderr_buf.to_ascii_lowercase();
        if lower.contains("--serve")
            || lower.contains("unexpected argument")
            || lower.contains("unrecognized")
        {
            let mut fallback_reports = Vec::with_capacity(certs.len());
            for cert in certs {
                fallback_reports.push(run_compiler_lab_audit_single(&clab, cert)?);
            }
            return Ok(fallback_reports);
        }
        return Err(format!(
            "compiler-lab validate vein-equiv --serve exited early ({status}): {}",
            stderr_buf.trim()
        ));
    }

    if !status.success() {
        return Err(format!(
            "compiler-lab validate vein-equiv --serve failed ({status}): {}",
            stderr_buf.trim()
        ));
    }

    Ok(reports)
}

fn run_compiler_lab_audit(cert_abs: &Path) -> Result<Option<serde_json::Value>, String> {
    let mut reports = run_compiler_lab_serve_batch(&[cert_abs])?;
    let Some(report) = reports.pop() else {
        return Err("compiler-lab validate vein-equiv returned no audit report".to_owned());
    };
    if report.get("passed").and_then(serde_json::Value::as_bool) != Some(true) {
        let detail = report
            .get("detail")
            .and_then(serde_json::Value::as_str)
            .unwrap_or("certificate audit failed");
        return Err(format!(
            "compiler-lab validate vein-equiv rejected {}: {detail}",
            cert_abs.display()
        ));
    }
    Ok(Some(report))
}

fn run_compiler_lab_mir_manifests(
    repo_roots: &BTreeMap<String, PathBuf>,
    excludes: &[String],
) -> Result<Vec<MirFunctionSummary>, String> {
    let clab = resolve_compiler_lab().ok_or_else(|| {
        "`compiler-lab` binary not found in PATH or ~/.local/bin for --use-compiler-lab-mir"
            .to_owned()
    })?;
    static MIR_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let walk_opts = WalkOptions {
        include_tests: false,
        excludes: excludes.to_vec(),
    };
    let mut all_summaries = Vec::new();
    for (repo_name, repo_root) in repo_roots {
        let manifests = walk_cargo_manifests(repo_root, &walk_opts)?;
        for (rel_path, manifest_text) in manifests {
            if !manifest_text.contains("[package]") {
                continue;
            }
            let manifest_abs = repo_root.join(&rel_path);
            let manifest_dir = manifest_abs.parent().unwrap_or(repo_root);
            let has_lib =
                manifest_dir.join("src/lib.rs").is_file() || manifest_text.contains("[lib]");
            if !has_lib {
                continue;
            }
            let seq = MIR_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let tmp_out =
                std::env::temp_dir().join(format!("vein-clab-mir-{}-{seq}", std::process::id()));
            let _ = fs::remove_dir_all(&tmp_out);
            let out = Command::new(&clab)
                .args(["validate", "vein-equiv", "--emit-mir-manifest"])
                .arg(&manifest_abs)
                .args(["--repo", repo_name, "--out"])
                .arg(&tmp_out)
                .arg("--json")
                .output()
                .map_err(|e| format!("failed to run {}: {e}", clab.display()))?;
            if !out.status.success() {
                let _ = fs::remove_dir_all(&tmp_out);
                let stderr = String::from_utf8_lossy(&out.stderr);
                let stdout = String::from_utf8_lossy(&out.stdout);
                return Err(format!(
                    "compiler-lab --emit-mir-manifest failed for {} ({}): {} {}",
                    manifest_abs.display(),
                    out.status,
                    stderr.trim(),
                    stdout.trim()
                ));
            }
            let mir_json_path = tmp_out.join("vein-mir.json");
            let mir_text = fs::read_to_string(&mir_json_path).map_err(|e| {
                let _ = fs::remove_dir_all(&tmp_out);
                format!(
                    "failed to read emitted MIR JSON {}: {e}",
                    mir_json_path.display()
                )
            })?;
            let _ = fs::remove_dir_all(&tmp_out);
            let parsed = parse_mir_json(&mir_text).map_err(|e| {
                format!(
                    "invalid MIR JSON emitted for {}: {e}",
                    manifest_abs.display()
                )
            })?;
            all_summaries.extend(parsed);
        }
    }
    Ok(all_summaries)
}

fn derive_logical_cert_path(
    cert_path: &Path,
    repo_roots: &BTreeMap<String, PathBuf>,
) -> Option<String> {
    let normalize_rel = |rel: &Path| -> Option<String> {
        let mut parts = Vec::new();
        for comp in rel.components() {
            match comp {
                Component::Normal(s) => parts.push(s.to_string_lossy().into_owned()),
                Component::CurDir => {}
                Component::ParentDir | Component::RootDir | Component::Prefix(_) => return None,
            }
        }
        if parts.is_empty() {
            None
        } else {
            Some(parts.join("/"))
        }
    };
    let cert_canon = fs::canonicalize(cert_path).ok();
    for root in repo_roots.values() {
        if let Ok(rel) = cert_path.strip_prefix(root)
            && let Some(norm) = normalize_rel(rel)
        {
            return Some(norm);
        }
        if let (Some(c), Ok(r)) = (&cert_canon, fs::canonicalize(root))
            && let Ok(rel) = c.strip_prefix(&r)
            && let Some(norm) = normalize_rel(rel)
        {
            return Some(norm);
        }
    }
    if cert_path.is_relative() {
        normalize_rel(cert_path)
    } else {
        None
    }
}

fn run_kamacite_proof_cert_receipt(
    cert_abs: &Path,
    cert_logical_path: Option<&str>,
    lean_bin: &Path,
    summary_json: &serde_json::Value,
    compiler_lab_audit: Option<&serde_json::Value>,
    receipt_out: &Path,
) -> Result<String, String> {
    let kamacite = resolve_kamacite_validate().ok_or_else(|| {
        "`kamacite-validate` binary not found in PATH or ~/.local/bin for --emit-kamacite-receipt"
            .to_owned()
    })?;
    let lean_ver = Command::new(lean_bin)
        .arg("--version")
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.lines().next().unwrap_or("unknown").trim().to_owned())
        .unwrap_or_else(|| "unknown".to_owned());
    if let Some(parent) = receipt_out.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create parent directory for {}: {e}",
                receipt_out.display()
            )
        })?;
    }
    static RECEIPT_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let seq = RECEIPT_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let summary_tmp = std::env::temp_dir().join(format!(
        "vein-kamacite-summary-{}-{seq}.json",
        std::process::id()
    ));
    fs::write(
        &summary_tmp,
        serde_json::to_vec_pretty(summary_json)
            .map_err(|e| format!("failed to serialize kamacite summary: {e}"))?,
    )
    .map_err(|e| format!("failed to write temp kamacite summary: {e}"))?;
    let audit_tmp = if let Some(audit_val) = compiler_lab_audit {
        let path = std::env::temp_dir().join(format!(
            "vein-kamacite-clab-audit-{}-{seq}.json",
            std::process::id()
        ));
        let bytes = serde_json::to_vec_pretty(audit_val).map_err(|e| {
            let _ = fs::remove_file(&summary_tmp);
            format!("failed to serialize compiler-lab audit: {e}")
        })?;
        fs::write(&path, bytes).map_err(|e| {
            let _ = fs::remove_file(&summary_tmp);
            format!("failed to write temp compiler-lab audit: {e}")
        })?;
        Some(path)
    } else {
        None
    };
    let mut cmd = Command::new(&kamacite);
    cmd.args(["validate-vein-proof-cert", "--cert"])
        .arg(cert_abs);
    if let Some(logical) = cert_logical_path {
        cmd.args(["--cert-logical-path", logical]);
    }
    cmd.arg("--summary")
        .arg(&summary_tmp)
        .args(["--lean-version", &lean_ver]);
    if let Some(audit_path) = &audit_tmp {
        cmd.arg("--compiler-lab-audit").arg(audit_path);
    }
    let mut k_out = cmd
        .arg("--out")
        .arg(receipt_out)
        .output()
        .map_err(|e| format!("failed to run {}: {e}", kamacite.display()));
    if let Ok(ref out) = k_out
        && !out.status.success()
        && audit_tmp.is_some()
        && String::from_utf8_lossy(&out.stderr)
            .contains("unknown validate-vein-proof-cert argument: --compiler-lab-audit")
    {
        let mut fallback = Command::new(&kamacite);
        fallback
            .args(["validate-vein-proof-cert", "--cert"])
            .arg(cert_abs);
        if let Some(logical) = cert_logical_path {
            fallback.args(["--cert-logical-path", logical]);
        }
        k_out = fallback
            .arg("--summary")
            .arg(&summary_tmp)
            .args(["--lean-version", &lean_ver, "--out"])
            .arg(receipt_out)
            .output()
            .map_err(|e| format!("failed to run {}: {e}", kamacite.display()));
    }
    let _ = fs::remove_file(&summary_tmp);
    if let Some(audit_path) = &audit_tmp {
        let _ = fs::remove_file(audit_path);
    }
    let k_out = k_out?;
    if !k_out.status.success() {
        let stderr = String::from_utf8_lossy(&k_out.stderr);
        let stdout = String::from_utf8_lossy(&k_out.stdout);
        return Err(format!(
            "kamacite validate-vein-proof-cert failed ({}): {} {}",
            k_out.status,
            stderr.trim(),
            stdout.trim()
        ));
    }
    Ok(receipt_out.to_string_lossy().into_owned())
}

fn run_kamacite_export_nickel_contracts(
    repo_roots: &BTreeMap<String, PathBuf>,
    nickel_sources: &[(String, String, String)],
) -> Result<Vec<NickelContractSpec>, String> {
    if nickel_sources.is_empty() {
        return Ok(Vec::new());
    }
    let kamacite = resolve_kamacite_validate().ok_or_else(|| {
        "`kamacite-validate` binary not found in PATH or ~/.local/bin for --use-kamacite-nickel"
            .to_owned()
    })?;
    let nickel_eval = resolve_nickel_binary();

    let mut files_by_repo: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (repo, path, _) in nickel_sources {
        files_by_repo
            .entry(repo.as_str())
            .or_default()
            .push(path.as_str());
    }

    let mut all_specs = Vec::new();
    for (repo, mut rel_paths) in files_by_repo {
        let Some(repo_root) = repo_roots.get(repo) else {
            continue;
        };
        rel_paths.sort_unstable();
        rel_paths.dedup();
        let mut cmd = Command::new(&kamacite);
        cmd.current_dir(repo_root).arg("export-nickel-contracts");
        for rel in &rel_paths {
            cmd.arg("--file").arg(rel);
        }
        if let Some(eval_bin) = &nickel_eval {
            cmd.arg("--evaluator-command").arg(eval_bin);
        }
        let out = cmd
            .output()
            .map_err(|e| format!("failed to run {}: {e}", kamacite.display()))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        if stdout.trim().is_empty() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            return Err(format!(
                "kamacite export-nickel-contracts failed for `{repo}` ({}): {}",
                out.status,
                stderr.trim()
            ));
        }
        let specs = parse_kamacite_nickel_contracts_json(repo, &stdout).map_err(|parse_err| {
            let stderr = String::from_utf8_lossy(&out.stderr);
            if stderr.trim().is_empty() {
                parse_err
            } else {
                format!("{parse_err} (stderr: {})", stderr.trim())
            }
        })?;
        all_specs.extend(specs);
    }

    all_specs.sort_by(|a, b| {
        (
            a.repo.as_str(),
            a.path.as_str(),
            a.symbol.as_str(),
            a.regex_pattern.as_str(),
        )
            .cmp(&(
                b.repo.as_str(),
                b.path.as_str(),
                b.symbol.as_str(),
                b.regex_pattern.as_str(),
            ))
    });
    Ok(all_specs)
}

struct RustNickelProbeOutcome {
    findings: Vec<RustNickelDriftFinding>,
    cache_hits: usize,
    cache_misses: usize,
}

fn probe_rust_nickel_candidates(
    lean_bin: &Path,
    candidates: &[RustNickelDriftCandidate],
    cache_opts: &CacheOptions,
) -> Result<RustNickelProbeOutcome, String> {
    let mut probe_cache = DriftProbeCache::open(cache_opts)?;
    let fingerprints: Vec<String> = candidates
        .iter()
        .map(rust_nickel_probe_fingerprint)
        .collect();

    let mut cached_verdicts: Vec<Option<CachedDriftVerdict>> = vec![None; candidates.len()];
    let mut miss_indices: Vec<usize> = Vec::new();
    let mut cache_hits = 0usize;
    for (idx, fp) in fingerprints.iter().enumerate() {
        if let Some(verdict) = probe_cache.get(fp) {
            cached_verdicts[idx] = Some(verdict.clone());
            cache_hits += 1;
        } else {
            miss_indices.push(idx);
        }
    }
    let cache_misses = miss_indices.len();

    let fresh_verdicts: Vec<(usize, CachedDriftVerdict)> = miss_indices
        .par_iter()
        .map(|&idx| {
            let cand = &candidates[idx];
            let (equiv_ok, _) =
                run_lean_probe_source(lean_bin, &cand.equiv_probe_lean, &format!("rn-eq-{idx}"));
            if equiv_ok {
                return (
                    idx,
                    CachedDriftVerdict {
                        equiv_ok: true,
                        left_implies_right: true,
                        right_implies_left: true,
                        counterexample: None,
                    },
                );
            }
            let rust_imp = run_lean_probe_source(
                lean_bin,
                &cand.rust_implies_nickel_lean,
                &format!("rn-ri-{idx}"),
            )
            .0;
            let nickel_imp = run_lean_probe_source(
                lean_bin,
                &cand.nickel_implies_rust_lean,
                &format!("rn-ni-{idx}"),
            )
            .0;
            let counterexample = cand.pointwise_cex_lean.as_deref().and_then(|src| {
                let (ok, out) = run_lean_probe_source(lean_bin, src, &format!("rn-cex-{idx}"));
                if ok {
                    None
                } else {
                    parse_bv_decide_counterexample(&out)
                }
            });
            (
                idx,
                CachedDriftVerdict {
                    equiv_ok: false,
                    left_implies_right: rust_imp,
                    right_implies_left: nickel_imp,
                    counterexample,
                },
            )
        })
        .collect();

    for (idx, verdict) in fresh_verdicts {
        probe_cache.insert(fingerprints[idx].clone(), verdict.clone());
        cached_verdicts[idx] = Some(verdict);
    }
    if let Err(err) = probe_cache.finish() {
        eprintln!("vein: warning: failed to save drift probe cache: {err}");
    }

    let findings: Vec<RustNickelDriftFinding> = candidates
        .iter()
        .zip(cached_verdicts)
        .filter_map(|(cand, verdict_opt)| {
            let verdict = verdict_opt?;
            Some(build_rust_nickel_finding_with_counterexample(
                cand,
                verdict.equiv_ok,
                verdict.left_implies_right,
                verdict.right_implies_left,
                verdict.counterexample,
            ))
        })
        .collect();

    Ok(RustNickelProbeOutcome {
        findings,
        cache_hits,
        cache_misses,
    })
}

pub(crate) fn parallel_index_algo_groups(
    rust_sources: &[(String, String, String)],
    min_nodes: usize,
) -> BTreeMap<(usize, String), Vec<IndexedAlgoFn>> {
    let entries: Vec<IndexedAlgoEntry> = rust_sources
        .par_iter()
        .flat_map_iter(|(repo, path, src)| index_algo_functions_in_file(repo, path, src, min_nodes))
        .collect();
    group_indexed_algo_functions(entries)
}

fn verify_rust_from_nickel_repairs(
    lean_bin: &Path,
    plans: Vec<RustDriftRepairPlan>,
    nickel_sources: &[(String, String, String)],
    kamacite_specs: &[NickelContractSpec],
    min_nodes: usize,
) -> Vec<RustDriftRepairPlan> {
    if plans.is_empty() {
        return Vec::new();
    }
    let nickel_by_key: BTreeMap<(&str, &str), &(String, String, String)> = nickel_sources
        .iter()
        .map(|entry| ((entry.0.as_str(), entry.1.as_str()), entry))
        .collect();

    let mut verified = Vec::new();
    for (plan_idx, plan) in plans.into_iter().enumerate() {
        let Some(&paired_nickel) = nickel_by_key.get(&(
            plan.canonical_site.repo.as_str(),
            plan.canonical_site.path.as_str(),
        )) else {
            continue;
        };
        let repaired_rust = vec![(
            plan.repo.clone(),
            plan.path.clone(),
            plan.repaired_source.clone(),
        )];
        let rust_groups = parallel_index_algo_groups(&repaired_rust, min_nodes.min(1));
        let candidates = find_rust_nickel_candidates_from_groups_with_specs(
            rust_groups,
            std::slice::from_ref(paired_nickel),
            kamacite_specs,
        );
        let Some(cand) = candidates.iter().find(|c| {
            c.rust_site.repo == plan.repo
                && c.rust_site.path == plan.path
                && c.rust_site.symbol == plan.symbol
                && c.rust_site.line == plan.line
                && c.nickel_site == plan.canonical_site
        }) else {
            continue;
        };
        let (ok, _) = run_lean_probe_source(
            lean_bin,
            &cand.equiv_probe_lean,
            &format!("rn-rust-fix-{plan_idx}"),
        );
        if ok {
            verified.push(plan);
        }
    }
    verified
}

fn verify_nickel_tightening_plans(
    lean_bin: &Path,
    plans: Vec<NickelTighteningPlan>,
    rust_sources: &[(String, String, String)],
    min_nodes: usize,
) -> Vec<NickelTighteningPlan> {
    if plans.is_empty() {
        return Vec::new();
    }
    let rust_by_key: BTreeMap<(&str, &str), &(String, String, String)> = rust_sources
        .iter()
        .map(|entry| ((entry.0.as_str(), entry.1.as_str()), entry))
        .collect();

    let mut verified = Vec::new();
    for (plan_idx, plan) in plans.into_iter().enumerate() {
        let mut paired_file_keys: BTreeSet<(&str, &str)> = BTreeSet::new();
        for site in &plan.paired_rust_sites {
            paired_file_keys.insert((site.repo.as_str(), site.path.as_str()));
        }
        let mut paired_rust_sources = Vec::with_capacity(paired_file_keys.len());
        let mut missing_source = false;
        for key in paired_file_keys {
            if let Some(&src) = rust_by_key.get(&key) {
                paired_rust_sources.push(src.clone());
            } else {
                missing_source = true;
                break;
            }
        }
        if missing_source || paired_rust_sources.is_empty() {
            continue;
        }

        let tightened_nickel = vec![(
            plan.repo.clone(),
            plan.path.clone(),
            plan.tightened_source.clone(),
        )];
        let rust_groups = parallel_index_algo_groups(&paired_rust_sources, min_nodes);
        let tightened_candidates =
            find_rust_nickel_candidates_from_groups(rust_groups, &tightened_nickel);

        let mut unique_probes: BTreeSet<String> = BTreeSet::new();
        let mut all_paired_found = true;
        for rust_site in &plan.paired_rust_sites {
            let matched = tightened_candidates.iter().find(|c| {
                &c.rust_site == rust_site
                    && c.nickel_site.repo == plan.repo
                    && c.nickel_site.path == plan.path
                    && c.nickel_site.symbol == plan.symbol
                    && c.nickel_site.line == plan.line
            });
            if let Some(cand) = matched {
                unique_probes.insert(cand.equiv_probe_lean.clone());
            } else {
                all_paired_found = false;
                break;
            }
        }
        if !all_paired_found || unique_probes.is_empty() {
            continue;
        }

        let probes: Vec<String> = unique_probes.into_iter().collect();
        let all_proven = probes.par_iter().enumerate().all(|(probe_idx, probe_src)| {
            run_lean_probe_source(
                lean_bin,
                probe_src,
                &format!("rn-fix-{plan_idx}-{probe_idx}"),
            )
            .0
        });
        if all_proven {
            verified.push(plan);
        }
    }
    verified
}

fn build_nickel_tightening_diff(
    plans: &[NickelTighteningPlan],
    nickel_sources: &[(String, String, String)],
) -> Result<String, String> {
    let source_map: BTreeMap<(&str, &str), &str> = nickel_sources
        .iter()
        .map(|(repo, path, src)| ((repo.as_str(), path.as_str()), src.as_str()))
        .collect();
    let mut edits_by_file: BTreeMap<(&str, &str), Vec<&FileEdit>> = BTreeMap::new();
    for plan in plans {
        edits_by_file
            .entry((plan.repo.as_str(), plan.path.as_str()))
            .or_default()
            .push(&plan.edit);
    }
    let mut combined = String::new();
    for ((repo, path), file_edits) in edits_by_file {
        let orig = source_map
            .get(&(repo, path))
            .copied()
            .ok_or_else(|| format!("missing Nickel source for `{repo}/{path}`"))?;
        let updated = apply_file_edits(Some(orig), &file_edits)?;
        combined.push_str(&render_unified_diff(path, orig, &updated));
    }
    Ok(combined)
}

fn run_check_rust_nickel_drift(cli: &CliArgs) -> Result<(), String> {
    let langs = BTreeSet::from([SourceLanguage::Rust, SourceLanguage::Nickel]);
    let walked = walk_cli_repos(cli, &langs)?;
    let diff_ranges = resolve_diff_ranges_by_repo(cli, &walked.repo_roots)?;
    let mut rust_sources = Vec::new();
    let mut nickel_sources = Vec::new();
    for (lang, repo, path, src) in walked.files {
        match lang {
            SourceLanguage::Rust => rust_sources.push((repo, path, src)),
            SourceLanguage::Nickel => nickel_sources.push((repo, path, src)),
            _ => {}
        }
    }
    let min_nodes = cli.min_tokens.unwrap_or(3);
    let kamacite_specs = if cli.use_kamacite_nickel && !nickel_sources.is_empty() {
        run_kamacite_export_nickel_contracts(&walked.repo_roots, &nickel_sources)?
    } else {
        Vec::new()
    };
    let mut candidates = if nickel_sources.is_empty() {
        Vec::new()
    } else {
        let rust_groups = parallel_index_algo_groups(&rust_sources, min_nodes);
        find_rust_nickel_candidates_from_groups_with_specs(
            rust_groups,
            &nickel_sources,
            &kamacite_specs,
        )
    };
    if diff_ranges.is_some() {
        candidates.retain(|c| {
            site_matches_diff_filter(
                diff_ranges.as_ref(),
                &c.rust_site.repo,
                &c.rust_site.path,
                c.rust_site.line,
            ) || site_matches_diff_filter(
                diff_ranges.as_ref(),
                &c.nickel_site.repo,
                &c.nickel_site.path,
                c.nickel_site.line,
            )
        });
    }

    let mut lean_bin_opt: Option<PathBuf> = None;
    let outcome = if candidates.is_empty() {
        RustNickelProbeOutcome {
            findings: Vec::new(),
            cache_hits: 0,
            cache_misses: 0,
        }
    } else {
        let lean_bin = resolve_lean_binary()?;
        let res = probe_rust_nickel_candidates(&lean_bin, &candidates, &cli.cache)?;
        lean_bin_opt = Some(lean_bin);
        res
    };
    let mut findings = outcome.findings;
    if let Some(filter) = load_mneme_decisions(cli)? {
        filter.filter_rust_nickel_drift(&mut findings);
    }

    let apply = cli.fix_rust_nickel_drift && cli.extract_mode == ExtractMode::Apply;
    let mut verified_plans: Vec<NickelTighteningPlan> = Vec::new();
    let mut unified_diff = String::new();
    let mut apply_outcomes: Vec<serde_json::Value> = Vec::new();
    let mut apply_errors: Vec<String> = Vec::new();
    let mut applied_contracts: BTreeSet<(String, String, String, usize)> = BTreeSet::new();

    if cli.fix_rust_nickel_drift {
        let planned = plan_rust_nickel_tightening(&findings, &nickel_sources);
        if !planned.is_empty() {
            let lean_bin = match &lean_bin_opt {
                Some(bin) => bin.clone(),
                None => {
                    let bin = resolve_lean_binary()?;
                    lean_bin_opt = Some(bin.clone());
                    bin
                }
            };
            verified_plans =
                verify_nickel_tightening_plans(&lean_bin, planned, &rust_sources, min_nodes);
            if !verified_plans.is_empty() {
                unified_diff = build_nickel_tightening_diff(&verified_plans, &nickel_sources)?;
            }
        }
        if apply && !verified_plans.is_empty() {
            let mut edits_by_repo: BTreeMap<String, Vec<FileEdit>> = BTreeMap::new();
            for plan in &verified_plans {
                edits_by_repo
                    .entry(plan.repo.clone())
                    .or_default()
                    .push(plan.edit.clone());
            }
            for (repo_name, repo_edits) in edits_by_repo {
                let Some(repo_dir) = walked.repo_roots.get(&repo_name) else {
                    apply_errors.push(format!("missing repository root for `{repo_name}`"));
                    continue;
                };
                let res = apply_edits_to_repo(repo_dir, &repo_name, &repo_edits, &cli.verify_mode);
                if res.is_ok() {
                    for plan in verified_plans.iter().filter(|p| p.repo == repo_name) {
                        applied_contracts.insert((
                            plan.repo.clone(),
                            plan.path.clone(),
                            plan.symbol.clone(),
                            plan.line,
                        ));
                    }
                } else {
                    apply_errors.push(
                        res.error_message()
                            .unwrap_or("Nickel tightening apply failed")
                            .to_owned(),
                    );
                }
                apply_outcomes.push(res.to_json());
            }
        }
    }

    let proven_equiv = findings
        .iter()
        .filter(|f| f.relation == DriftRelation::ProvenEquivalent)
        .count();
    let drifted = findings.len().saturating_sub(proven_equiv);
    let high_confidence_weaker = findings
        .iter()
        .filter(|f| f.high_confidence && f.relation == DriftRelation::StrictlyWeaker)
        .count();

    let mut lean_cert_path: Option<String> = None;
    let mut lean_cert_theorem_count = 0usize;
    let mut compiler_lab_audit: Option<serde_json::Value> = None;
    let mut triple_kernel_audit: Option<vein_core::TripleKernelModuleReport> = None;
    let mut kamacite_receipt_path: Option<String> = None;

    if let Some(cert_out) = &cli.emit_lean_certs {
        if let Some((bundle, count)) = render_rust_nickel_equiv_certs_bundle(&candidates, &findings)
        {
            if let Some(parent) = cert_out.parent()
                && !parent.as_os_str().is_empty()
            {
                fs::create_dir_all(parent).map_err(|e| {
                    format!(
                        "failed to create parent directory for {}: {e}",
                        cert_out.display()
                    )
                })?;
            }
            fs::write(cert_out, &bundle)
                .map_err(|e| format!("failed to write {}: {e}", cert_out.display()))?;
            lean_cert_path = Some(cert_out.to_string_lossy().into_owned());
            lean_cert_theorem_count = count;

            if cli.verify_compiler_lab {
                compiler_lab_audit = run_compiler_lab_audit(cert_out)?;
            }
            if cli.verify_triple_kernel {
                let root = cert_out
                    .parent()
                    .filter(|p| !p.as_os_str().is_empty())
                    .unwrap_or_else(|| Path::new("."));
                triple_kernel_audit = Some(triple_kernel::verify_one_lean_file_strict(
                    root,
                    cert_out,
                    &vein_core::TripleKernelPolicy::default(),
                )?);
            }
            if let Some(receipt_out) = &cli.emit_kamacite_receipt {
                let lean_bin = match &lean_bin_opt {
                    Some(bin) => bin.clone(),
                    None => resolve_lean_binary()?,
                };
                let summary_json = serde_json::json!({
                    "shared_crate_name": "rust-nickel-equiv",
                    "consolidated_classes": 0,
                    "lean_verified_members": count,
                    "rewritten_functions": 0,
                    "inlined_wrappers": 0,
                    "adopted_drift_functions": 0,
                    "emitted_witness_tests": 0,
                    "drift_findings": &findings,
                    "rust_nickel_verified": proven_equiv,
                    "rust_nickel_drifted": drifted,
                });
                let logical_cert = derive_logical_cert_path(cert_out, &walked.repo_roots);
                kamacite_receipt_path = Some(run_kamacite_proof_cert_receipt(
                    cert_out,
                    logical_cert.as_deref(),
                    &lean_bin,
                    &summary_json,
                    compiler_lab_audit.as_ref(),
                    receipt_out,
                )?);
            }
        } else {
            if cli.verify_compiler_lab {
                return Err(
                    "--verify-compiler-lab requires at least one ProvenEquivalent Rust <-> Nickel pair to emit a Lean 4 certificate"
                        .to_owned(),
                );
            }
            if cli.emit_kamacite_receipt.is_some() {
                return Err(
                    "--emit-kamacite-receipt requires at least one ProvenEquivalent Rust <-> Nickel pair to emit a Lean 4 certificate"
                        .to_owned(),
                );
            }
        }
    }

    if cli.emit_mneme.is_some() || cli.emit_mneme_miner.is_some() {
        let kamacite_blake3 = kamacite_receipt_path
            .as_deref()
            .and_then(|p| file_blake3_hex(Path::new(p)));
        let clab_blake3 = compiler_lab_audit.as_ref().and_then(json_blake3_hex);
        let lean_ver = lean_bin_opt.as_deref().and_then(detect_lean_version);
        render::emit_mneme_epistemic_outputs(
            cli,
            &EpistemicEmitPayload {
                rust_nickel_drift: &findings,
                lean_verified: true,
                lean_version: lean_ver.as_deref(),
                kamacite_receipt_blake3: kamacite_blake3.as_deref(),
                compiler_lab_audit_blake3: clab_blake3.as_deref(),
                ..Default::default()
            },
        )?;
    }

    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            let sarif = render_rust_nickel_drift_sarif(&findings);
            serde_json::to_writer_pretty(&mut out, &sarif)
                .map_err(|e| format!("failed to write SARIF output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Json => {
            let mut payload = serde_json::json!({
                "mode": "rust-nickel-drift",
                "finding_count": findings.len(),
                "proven_equivalent_count": proven_equiv,
                "drifted_count": drifted,
                "high_confidence_weaker_count": high_confidence_weaker,
                "cache_hits": outcome.cache_hits,
                "cache_misses": outcome.cache_misses,
                "findings": findings,
            });
            if cli.emit_lean_certs.is_some()
                && let Some(obj) = payload.as_object_mut()
            {
                obj.insert(
                    "lean_cert_path".to_owned(),
                    serde_json::json!(&lean_cert_path),
                );
                obj.insert(
                    "lean_cert_theorem_count".to_owned(),
                    serde_json::json!(lean_cert_theorem_count),
                );
                obj.insert(
                    "compiler_lab_audit".to_owned(),
                    serde_json::json!(&compiler_lab_audit),
                );
                if cli.verify_triple_kernel {
                    obj.insert(
                        "triple_kernel_audit".to_owned(),
                        serde_json::json!(&triple_kernel_audit),
                    );
                }
                obj.insert(
                    "kamacite_receipt_path".to_owned(),
                    serde_json::json!(&kamacite_receipt_path),
                );
            }
            if cli.fix_rust_nickel_drift
                && let Some(obj) = payload.as_object_mut()
            {
                obj.insert(
                    "fix_mode".to_owned(),
                    serde_json::json!(if apply { "apply" } else { "dry-run" }),
                );
                obj.insert(
                    "planned_fixes".to_owned(),
                    serde_json::json!(&verified_plans),
                );
                obj.insert("unified_diff".to_owned(), serde_json::json!(&unified_diff));
                obj.insert(
                    "applied".to_owned(),
                    serde_json::json!(
                        apply && apply_errors.is_empty() && !verified_plans.is_empty()
                    ),
                );
                if apply {
                    obj.insert(
                        "apply_outcomes".to_owned(),
                        serde_json::json!(&apply_outcomes),
                    );
                }
            }
            serde_json::to_writer_pretty(&mut out, &payload)
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            writeln!(
                out,
                "rust-nickel-drift: {} pair(s) checked ({} proven-equivalent, {} drifted [{} high-confidence weaker])",
                findings.len(),
                proven_equiv,
                drifted,
                high_confidence_weaker
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            for f in &findings {
                let rel = match f.relation {
                    DriftRelation::ProvenEquivalent => "proven-equivalent",
                    DriftRelation::StrictlyWeaker => "nickel-strictly-weaker",
                    DriftRelation::StrictlyStronger => "nickel-strictly-stronger",
                    DriftRelation::Incomparable => "incomparable",
                };
                let conf = if f.high_confidence {
                    ""
                } else {
                    " [low-confidence]"
                };
                let witness = f
                    .full_input_witness
                    .as_deref()
                    .map(|w| format!(" | witness: {w:?}"))
                    .unwrap_or_default();
                let cex = f
                    .counterexample
                    .as_deref()
                    .map(|c| format!(" | counterexample: {c}"))
                    .unwrap_or_default();
                writeln!(
                    out,
                    "  [{rel}]{conf} Rust {}/{}:{} {} <-> Nickel {}/{}:{} {}{cex}{witness}",
                    f.rust_site.repo,
                    f.rust_site.path,
                    f.rust_site.line,
                    f.rust_site.symbol,
                    f.nickel_site.repo,
                    f.nickel_site.path,
                    f.nickel_site.line,
                    f.nickel_site.symbol,
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if let Some(cert_p) = &lean_cert_path {
                writeln!(
                    out,
                    "  lean-certs: {cert_p} ({lean_cert_theorem_count} theorem(s))"
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if compiler_lab_audit.is_some() {
                writeln!(out, "  compiler-lab-audit: passed")
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if let Some(receipt_p) = &kamacite_receipt_path {
                writeln!(out, "  kamacite-receipt: {receipt_p}")
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if cli.fix_rust_nickel_drift {
                let mode_label = if apply { "apply" } else { "dry-run" };
                writeln!(
                    out,
                    "rust-nickel-fix ({mode_label}): {} Lean-verified tightening edit(s)",
                    verified_plans.len()
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
                for plan in &verified_plans {
                    writeln!(out, "  {}", plan.summary)
                        .map_err(|e| format!("failed to write output: {e}"))?;
                }
                if !apply && !unified_diff.is_empty() {
                    write!(out, "{unified_diff}")
                        .map_err(|e| format!("failed to write diff: {e}"))?;
                }
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    if !apply_errors.is_empty() {
        return Err(apply_errors.join("; "));
    }
    let remaining_drifted = findings
        .iter()
        .filter(|f| {
            f.relation != DriftRelation::ProvenEquivalent
                && !applied_contracts.contains(&(
                    f.nickel_site.repo.clone(),
                    f.nickel_site.path.clone(),
                    f.nickel_site.symbol.clone(),
                    f.nickel_site.line,
                ))
        })
        .count();
    let remaining_high_confidence_weaker = findings
        .iter()
        .filter(|f| {
            f.high_confidence
                && f.relation == DriftRelation::StrictlyWeaker
                && !applied_contracts.contains(&(
                    f.nickel_site.repo.clone(),
                    f.nickel_site.path.clone(),
                    f.nickel_site.symbol.clone(),
                    f.nickel_site.line,
                ))
        })
        .count();
    if cli.fail_on_rust_nickel_drift && remaining_drifted > 0 {
        return Err(format!(
            "--fail-on-rust-nickel-drift: found {remaining_drifted} drifted Rust <-> Nickel contract pair(s)"
        ));
    }
    if cli.fail_on_weaker_rust_nickel_drift && remaining_high_confidence_weaker > 0 {
        return Err(format!(
            "--fail-on-weaker-rust-nickel-drift: found {remaining_high_confidence_weaker} high-confidence weaker Nickel contract pair(s)"
        ));
    }
    Ok(())
}

fn verify_rust_drift_repair_plans(
    lean_bin: &Path,
    plans: Vec<RustDriftRepairPlan>,
    rust_sources: &[(String, String, String)],
    min_nodes: usize,
) -> Vec<RustDriftRepairPlan> {
    if plans.is_empty() {
        return Vec::new();
    }
    let source_map: BTreeMap<(&str, &str), &str> = rust_sources
        .iter()
        .map(|(r, p, s)| ((r.as_str(), p.as_str()), s.as_str()))
        .collect();
    plans
        .into_par_iter()
        .enumerate()
        .filter_map(|(idx, plan)| {
            let canonical_src = source_map.get(&(
                plan.canonical_site.repo.as_str(),
                plan.canonical_site.path.as_str(),
            ))?;
            let probe = synthesize_rust_drift_repair_lean_probe(&plan, canonical_src, min_nodes)?;
            let (ok, _) = run_lean_probe_source(lean_bin, &probe, &format!("sd-fix-{idx}"));
            if ok { Some(plan) } else { None }
        })
        .collect()
}

fn render_edits_unified_diff(edits: &[FileEdit], sources: &[(String, String, String)]) -> String {
    let source_map: BTreeMap<(&str, &str), &str> = sources
        .iter()
        .map(|(r, p, s)| ((r.as_str(), p.as_str()), s.as_str()))
        .collect();
    let mut by_file: BTreeMap<(&str, &str), Vec<&FileEdit>> = BTreeMap::new();
    for edit in edits {
        by_file
            .entry((edit.repo.as_str(), edit.path.as_str()))
            .or_default()
            .push(edit);
    }
    let mut diff_out = String::new();
    for ((repo, path), file_edits) in by_file {
        let Some(&orig) = source_map.get(&(repo, path)) else {
            continue;
        };
        if let Ok(updated) = apply_file_edits(Some(orig), &file_edits) {
            diff_out.push_str(&render_unified_diff(path, orig, &updated));
        }
    }
    diff_out
}

fn apply_edits_in_memory(
    sources: &mut [(String, String, String)],
    edits: &[FileEdit],
) -> Result<(), String> {
    let mut by_file: BTreeMap<(&str, &str), Vec<&FileEdit>> = BTreeMap::new();
    for edit in edits {
        by_file
            .entry((edit.repo.as_str(), edit.path.as_str()))
            .or_default()
            .push(edit);
    }
    for (repo, path, src) in sources.iter_mut() {
        if let Some(file_edits) = by_file.get(&(repo.as_str(), path.as_str())) {
            *src = apply_file_edits(Some(src.as_str()), file_edits)?;
        }
    }
    Ok(())
}

fn apply_edits_by_repo(
    edits: &[FileEdit],
    repo_roots: &BTreeMap<String, PathBuf>,
    verify_mode: &VerifyMode,
) -> Result<(), String> {
    let mut by_repo: BTreeMap<&str, Vec<FileEdit>> = BTreeMap::new();
    for edit in edits {
        by_repo
            .entry(edit.repo.as_str())
            .or_default()
            .push(edit.clone());
    }
    for (repo, repo_edits) in by_repo {
        let Some(root) = repo_roots.get(repo) else {
            return Err(format!("repository `{repo}` missing from walkable roots"));
        };
        let res = apply_edits_to_repo(root, repo, &repo_edits, verify_mode);
        if let Some(err) = res.error_message() {
            return Err(format!(
                "failed to apply verified drift repairs in `{repo}`: {err}"
            ));
        }
    }
    Ok(())
}

fn run_fix_all_drift(cli: &CliArgs) -> Result<(), String> {
    reject_sarif(cli, "--fix-all-drift")?;
    let langs = BTreeSet::from([SourceLanguage::Rust, SourceLanguage::Nickel]);
    let walked = walk_cli_repos(cli, &langs)?;
    let diff_ranges = resolve_diff_ranges_by_repo(cli, &walked.repo_roots)?;
    let kiln_excluded_paths = walked.kiln_excludes;
    let mut rust_sources = Vec::new();
    let mut nickel_sources = Vec::new();
    for (lang, repo, path, src) in walked.files {
        match lang {
            SourceLanguage::Rust => rust_sources.push((repo, path, src)),
            SourceLanguage::Nickel => nickel_sources.push((repo, path, src)),
            _ => {}
        }
    }
    let min_nodes = cli.min_tokens.unwrap_or(3);
    let sd_cfg = SemanticDriftConfig {
        min_nodes,
        min_similarity: cli.explicit_min_jaccard.unwrap_or(0.55),
    };
    let lean_bin = resolve_lean_binary()?;

    // Stage 1: Rust semantic-drift repair (Lean-4-verified against canonical sibling).
    let rust_groups_before = parallel_index_algo_groups(&rust_sources, min_nodes);
    let mut sd_candidates =
        find_semantic_drift_candidates_from_groups(&rust_groups_before, &sd_cfg);
    if diff_ranges.is_some() {
        sd_candidates.retain(|c| {
            c.drift_sites
                .iter()
                .any(|s| site_matches_diff_filter(diff_ranges.as_ref(), &s.repo, &s.path, s.line))
        });
    }
    let mneme_decisions = load_mneme_decisions(cli)?;
    let mut sd_findings = if sd_candidates.is_empty() {
        Vec::new()
    } else {
        probe_semantic_drift_candidates(
            &lean_bin,
            &sd_candidates,
            &cli.cache,
            cli.drift_include_cross_domain,
        )?
        .findings
    };
    if let Some(filter) = mneme_decisions.as_ref() {
        filter.filter_semantic_drift(&mut sd_findings);
    }
    let planned_rust = plan_semantic_drift_repairs(&sd_findings, &rust_sources);
    let mut verified_rust =
        verify_rust_drift_repair_plans(&lean_bin, planned_rust, &rust_sources, min_nodes);
    let rust_edits: Vec<FileEdit> = verified_rust.iter().map(|p| p.edit.clone()).collect();
    let mut unified_diff = render_edits_unified_diff(&rust_edits, &rust_sources);
    if !rust_edits.is_empty() {
        apply_edits_in_memory(&mut rust_sources, &rust_edits)?;
        if cli.extract_mode == ExtractMode::Apply {
            apply_edits_by_repo(&rust_edits, &walked.repo_roots, &cli.verify_mode)?;
        }
    }

    // Stage 2: Rust <-> Nickel bidirectional repair on post-Stage-1 Rust sources:
    //   2a) Repair standalone Rust validators strictly weaker than paired Nickel contracts.
    //   2b) Tighten Nickel contracts strictly weaker than paired Rust validators.
    let kamacite_specs = if cli.use_kamacite_nickel && !nickel_sources.is_empty() {
        run_kamacite_export_nickel_contracts(&walked.repo_roots, &nickel_sources)?
    } else {
        Vec::new()
    };
    let rust_groups_after = parallel_index_algo_groups(&rust_sources, min_nodes);
    let mut rn_candidates = find_rust_nickel_candidates_from_groups_with_specs(
        rust_groups_after,
        &nickel_sources,
        &kamacite_specs,
    );
    if diff_ranges.is_some() {
        rn_candidates.retain(|c| {
            site_matches_diff_filter(
                diff_ranges.as_ref(),
                &c.rust_site.repo,
                &c.rust_site.path,
                c.rust_site.line,
            ) || site_matches_diff_filter(
                diff_ranges.as_ref(),
                &c.nickel_site.repo,
                &c.nickel_site.path,
                c.nickel_site.line,
            )
        });
    }
    let mut rn_findings = if rn_candidates.is_empty() {
        Vec::new()
    } else {
        probe_rust_nickel_candidates(&lean_bin, &rn_candidates, &cli.cache)?.findings
    };
    if let Some(filter) = mneme_decisions.as_ref() {
        filter.filter_rust_nickel_drift(&mut rn_findings);
    }
    let planned_rust_from_rn = plan_rust_repairs_from_nickel_drift(&rn_findings, &rust_sources);
    let verified_rust_from_rn = verify_rust_from_nickel_repairs(
        &lean_bin,
        planned_rust_from_rn,
        &nickel_sources,
        &kamacite_specs,
        min_nodes,
    );
    let rn_rust_edits: Vec<FileEdit> = verified_rust_from_rn
        .iter()
        .map(|p| p.edit.clone())
        .collect();
    if !rn_rust_edits.is_empty() {
        unified_diff.push_str(&render_edits_unified_diff(&rn_rust_edits, &rust_sources));
        apply_edits_in_memory(&mut rust_sources, &rn_rust_edits)?;
        if cli.extract_mode == ExtractMode::Apply {
            apply_edits_by_repo(&rn_rust_edits, &walked.repo_roots, &cli.verify_mode)?;
        }
        verified_rust.extend(verified_rust_from_rn);
    }
    let planned_nickel = plan_rust_nickel_tightening(&rn_findings, &nickel_sources);
    let verified_nickel =
        verify_nickel_tightening_plans(&lean_bin, planned_nickel, &rust_sources, min_nodes);
    let nickel_edits: Vec<FileEdit> = verified_nickel.iter().map(|p| p.edit.clone()).collect();
    unified_diff.push_str(&render_edits_unified_diff(&nickel_edits, &nickel_sources));
    if !nickel_edits.is_empty() {
        apply_edits_in_memory(&mut nickel_sources, &nickel_edits)?;
        if cli.extract_mode == ExtractMode::Apply {
            apply_edits_by_repo(&nickel_edits, &walked.repo_roots, &VerifyMode::Off)?;
        }
    }

    // Stage 3: Post-fix Rust <-> Nickel convergence check + optional cert & Kamacite receipt.
    let final_rust_groups = parallel_index_algo_groups(&rust_sources, min_nodes);
    let final_rn_candidates = find_rust_nickel_candidates_from_groups_with_specs(
        final_rust_groups,
        &nickel_sources,
        &kamacite_specs,
    );
    let mut final_rn_findings = if final_rn_candidates.is_empty() {
        Vec::new()
    } else {
        probe_rust_nickel_candidates(&lean_bin, &final_rn_candidates, &cli.cache)?.findings
    };
    if let Some(filter) = mneme_decisions.as_ref() {
        filter.filter_rust_nickel_drift(&mut final_rn_findings);
    }
    let final_proven_equiv = final_rn_findings
        .iter()
        .filter(|f| f.relation == DriftRelation::ProvenEquivalent)
        .count();
    let final_drifted = final_rn_findings.len().saturating_sub(final_proven_equiv);
    let final_hc_weaker_rn = final_rn_findings
        .iter()
        .filter(|f| f.high_confidence && f.relation == DriftRelation::StrictlyWeaker)
        .count();

    let mut lean_cert_path: Option<String> = None;
    let mut lean_cert_theorem_count = 0usize;
    let mut compiler_lab_audit: Option<serde_json::Value> = None;
    let mut kamacite_receipt_path: Option<String> = None;
    if let Some(cert_out) = &cli.emit_lean_certs {
        if let Some((bundle, count)) =
            render_rust_nickel_equiv_certs_bundle(&final_rn_candidates, &final_rn_findings)
        {
            if let Some(parent) = cert_out.parent()
                && !parent.as_os_str().is_empty()
            {
                fs::create_dir_all(parent).map_err(|e| {
                    format!(
                        "failed to create parent directory for {}: {e}",
                        cert_out.display()
                    )
                })?;
            }
            fs::write(cert_out, &bundle)
                .map_err(|e| format!("failed to write {}: {e}", cert_out.display()))?;
            lean_cert_path = Some(cert_out.to_string_lossy().into_owned());
            lean_cert_theorem_count = count;
            if cli.verify_compiler_lab {
                compiler_lab_audit = run_compiler_lab_audit(cert_out)?;
            }
            if cli.verify_triple_kernel {
                let root = cert_out
                    .parent()
                    .filter(|p| !p.as_os_str().is_empty())
                    .unwrap_or_else(|| Path::new("."));
                triple_kernel::verify_one_lean_file_strict(
                    root,
                    cert_out,
                    &vein_core::TripleKernelPolicy::default(),
                )?;
            }
            if let Some(receipt_out) = &cli.emit_kamacite_receipt {
                let summary_json = serde_json::json!({
                    "shared_crate_name": "fix-all-drift",
                    "consolidated_classes": 0,
                    "lean_verified_members": count + verified_rust.len(),
                    "rewritten_functions": verified_rust.len(),
                    "inlined_wrappers": 0,
                    "adopted_drift_functions": verified_rust.len(),
                    "emitted_witness_tests": 0,
                    "drift_findings": &final_rn_findings,
                    "rust_nickel_verified": final_proven_equiv,
                    "rust_nickel_drifted": final_drifted,
                });
                let logical_cert = derive_logical_cert_path(cert_out, &walked.repo_roots);
                kamacite_receipt_path = Some(run_kamacite_proof_cert_receipt(
                    cert_out,
                    logical_cert.as_deref(),
                    &lean_bin,
                    &summary_json,
                    compiler_lab_audit.as_ref(),
                    receipt_out,
                )?);
            }
        } else if cli.verify_compiler_lab || cli.emit_kamacite_receipt.is_some() {
            return Err(
                "--verify-compiler-lab / --emit-kamacite-receipt require at least one ProvenEquivalent Rust <-> Nickel pair"
                    .to_owned(),
            );
        }
    }

    let applied = cli.extract_mode == ExtractMode::Apply
        && (!verified_rust.is_empty() || !verified_nickel.is_empty());
    if cli.emit_mneme.is_some() || cli.emit_mneme_miner.is_some() {
        let kamacite_blake3 = kamacite_receipt_path
            .as_deref()
            .and_then(|p| file_blake3_hex(Path::new(p)));
        let clab_blake3 = compiler_lab_audit.as_ref().and_then(json_blake3_hex);
        let lean_ver = detect_lean_version(&lean_bin);
        let outcomes = [MnemeConsolidationOutcome {
            shared_crate_name: "fix-all-drift".to_owned(),
            applied,
            consolidated_classes: 0,
            lean_verified_members: lean_cert_theorem_count
                + verified_rust.len()
                + verified_nickel.len(),
            rewritten_functions: verified_rust.len() + verified_nickel.len(),
            adopted_drift_functions: verified_rust.len(),
            proof_cert_path: lean_cert_path.clone(),
            kamacite_receipt_blake3: kamacite_blake3.clone(),
            compiler_lab_audit_blake3: clab_blake3.clone(),
            lean_version: lean_ver.clone(),
        }];
        render::emit_mneme_epistemic_outputs(
            cli,
            &EpistemicEmitPayload {
                semantic_drift: &sd_findings,
                rust_nickel_drift: &final_rn_findings,
                consolidation_outcomes: &outcomes,
                lean_verified: true,
                lean_version: lean_ver.as_deref(),
                kamacite_receipt_blake3: kamacite_blake3.as_deref(),
                compiler_lab_audit_blake3: clab_blake3.as_deref(),
                ..Default::default()
            },
        )?;
    }
    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --fix-all-drift".to_owned());
        }
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "mode": "fix-all-drift",
                "applied": applied,
                "rust_repair_count": verified_rust.len(),
                "nickel_repair_count": verified_nickel.len(),
                "rust_repairs": verified_rust,
                "nickel_repairs": verified_nickel,
                "post_fix_proven_equivalent_count": final_proven_equiv,
                "post_fix_drifted_count": final_drifted,
                "post_fix_high_confidence_weaker_rust_nickel_count": final_hc_weaker_rn,
                "kiln_excluded_paths": kiln_excluded_paths,
                "unified_diff": unified_diff,
                "lean_cert_path": lean_cert_path,
                "lean_cert_theorem_count": lean_cert_theorem_count,
                "compiler_lab_audit": compiler_lab_audit,
                "kamacite_receipt_path": kamacite_receipt_path,
            });
            serde_json::to_writer_pretty(&mut out, &payload)
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            let action = if applied {
                "applied"
            } else {
                "planned (dry-run)"
            };
            writeln!(
                out,
                "fix-all-drift [{action}]: {} Lean-verified Rust repair(s), {} Lean-verified Nickel repair(s); post-fix Rust<->Nickel: {} proven-equivalent, {} high-confidence weaker",
                verified_rust.len(),
                verified_nickel.len(),
                final_proven_equiv,
                final_hc_weaker_rn
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            for p in &verified_rust {
                writeln!(out, "  [rust:{}] {}", p.repair_kind, p.summary)
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            for p in &verified_nickel {
                writeln!(out, "  [nickel] {}", p.summary)
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if !unified_diff.is_empty() {
                write!(out, "{unified_diff}")
                    .map_err(|e| format!("failed to write unified diff: {e}"))?;
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    Ok(())
}

fn run_find_semantic_drift(cli: &CliArgs) -> Result<(), String> {
    let rust_only = BTreeSet::from([SourceLanguage::Rust]);
    let walked = walk_cli_repos(cli, &rust_only)?;
    let diff_ranges = resolve_diff_ranges_by_repo(cli, &walked.repo_roots)?;
    let kiln_excluded_paths = walked.kiln_excludes;
    let sources: Vec<(String, String, String)> = walked
        .files
        .into_iter()
        .map(|(_, repo, path, src)| (repo, path, src))
        .collect();
    let cfg = SemanticDriftConfig {
        min_nodes: cli.min_tokens.unwrap_or(3),
        min_similarity: cli.explicit_min_jaccard.unwrap_or(0.55),
    };
    let groups = parallel_index_algo_groups(&sources, cfg.min_nodes);
    let mut candidates = find_semantic_drift_candidates_from_groups(&groups, &cfg);
    if diff_ranges.is_some() {
        candidates.retain(|c| {
            c.drift_sites
                .iter()
                .any(|s| site_matches_diff_filter(diff_ranges.as_ref(), &s.repo, &s.path, s.line))
        });
    }
    let outcome = if candidates.is_empty() {
        DriftProbeOutcome {
            findings: Vec::new(),
            cache_hits: 0,
            cache_misses: 0,
        }
    } else {
        let lean_bin = resolve_lean_binary()?;
        probe_semantic_drift_candidates(
            &lean_bin,
            &candidates,
            &cli.cache,
            cli.drift_include_cross_domain,
        )?
    };
    let mut findings = outcome.findings;
    if let Some(filter) = load_mneme_decisions(cli)? {
        filter.filter_semantic_drift(&mut findings);
    }

    let mut verified_repairs: Vec<RustDriftRepairPlan> = Vec::new();
    let mut repairs_applied = false;
    let mut repair_diff = String::new();
    if cli.fix_semantic_drift && !findings.is_empty() {
        let lean_bin = resolve_lean_binary()?;
        let planned = plan_semantic_drift_repairs(&findings, &sources);
        verified_repairs =
            verify_rust_drift_repair_plans(&lean_bin, planned, &sources, cfg.min_nodes);
        let edits: Vec<FileEdit> = verified_repairs.iter().map(|p| p.edit.clone()).collect();
        repair_diff = render_edits_unified_diff(&edits, &sources);
        if cli.extract_mode == ExtractMode::Apply && !edits.is_empty() {
            apply_edits_by_repo(&edits, &walked.repo_roots, &cli.verify_mode)?;
            repairs_applied = true;
        }
    }

    let strictly_weaker = findings
        .iter()
        .filter(|f| f.relation == DriftRelation::StrictlyWeaker)
        .count();
    let high_confidence_weaker = findings
        .iter()
        .filter(|f| f.high_confidence && f.relation == DriftRelation::StrictlyWeaker)
        .count();
    let strictly_stronger = findings
        .iter()
        .filter(|f| f.relation == DriftRelation::StrictlyStronger)
        .count();
    let incomparable = findings
        .iter()
        .filter(|f| f.relation == DriftRelation::Incomparable)
        .count();

    if cli.emit_mneme.is_some() || cli.emit_mneme_miner.is_some() {
        render::emit_mneme_epistemic_outputs(
            cli,
            &EpistemicEmitPayload {
                semantic_drift: &findings,
                lean_verified: true,
                ..Default::default()
            },
        )?;
    }

    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            let sarif = render_semantic_drift_sarif(&findings);
            serde_json::to_writer_pretty(&mut out, &sarif)
                .map_err(|e| format!("failed to write SARIF output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "mode": "semantic-drift",
                "finding_count": findings.len(),
                "strictly_weaker_count": strictly_weaker,
                "high_confidence_weaker_count": high_confidence_weaker,
                "strictly_stronger_count": strictly_stronger,
                "incomparable_count": incomparable,
                "cache_hits": outcome.cache_hits,
                "cache_misses": outcome.cache_misses,
                "kiln_excluded_paths": kiln_excluded_paths,
                "applied": repairs_applied,
                "planned_repairs": verified_repairs,
                "unified_diff": repair_diff,
                "findings": findings,
            });
            serde_json::to_writer_pretty(&mut out, &payload)
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            writeln!(
                out,
                "semantic-drift: {} finding(s) ({} strictly-weaker [{} high-confidence], {} strictly-stronger, {} incomparable)",
                findings.len(),
                strictly_weaker,
                high_confidence_weaker,
                strictly_stronger,
                incomparable
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            if !kiln_excluded_paths.is_empty() {
                writeln!(out, "  kiln-excluded: {}", kiln_excluded_paths.join(", "))
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            for f in &findings {
                let rel = match f.relation {
                    DriftRelation::StrictlyWeaker => "strictly-weaker",
                    DriftRelation::StrictlyStronger => "strictly-stronger",
                    DriftRelation::Incomparable => "incomparable",
                    DriftRelation::ProvenEquivalent => "proven-equivalent",
                };
                let conf = if f.high_confidence {
                    ""
                } else {
                    " [low-confidence]"
                };
                let cex = f
                    .counterexample
                    .as_deref()
                    .map(|c| format!(" | counterexample: {c}"))
                    .unwrap_or_default();
                let witness = f
                    .full_input_witness
                    .as_deref()
                    .map(|w| format!(" | witness: {w:?}"))
                    .unwrap_or_default();
                let shared = if f.shared_names.is_empty() {
                    String::new()
                } else {
                    format!(" [shared: {}]", f.shared_names.join(", "))
                };
                writeln!(
                    out,
                    "  [{rel}]{conf} {} fn(s) vs {} canonical fn(s) ({}){shared}{cex}{witness}",
                    f.drift_sites.len(),
                    f.canonical_sites.len(),
                    f.signature_key
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
                for site in &f.drift_sites {
                    writeln!(
                        out,
                        "    drift: {}/{}:{} {}",
                        site.repo, site.path, site.line, site.symbol
                    )
                    .map_err(|e| format!("failed to write output: {e}"))?;
                }
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    if cli.fail_on_weaker_drift && high_confidence_weaker > 0 {
        return Err(format!(
            "--fail-on-weaker-drift: found {high_confidence_weaker} high-confidence strictly-weaker semantic drift finding(s)"
        ));
    }
    Ok(())
}

fn run_find_nickel_drift(cli: &CliArgs) -> Result<(), String> {
    reject_sarif(cli, "--find-nickel-drift")?;
    let (_, walk_opts, _) = load_walk_options(cli, false)?;
    let repos = resolve_repo_names(&cli.repos)?;
    let nickel_only = BTreeSet::from([SourceLanguage::Nickel]);

    let mut sources: Vec<(String, String, String)> = Vec::new();
    for (repo_name, repo_dir) in &repos {
        let files = walk_source_files(repo_dir, &walk_opts, &nickel_only)?;
        for (file, _) in files {
            sources.push((repo_name.clone(), file.rel_path, file.source));
        }
    }

    let report = vein_core::find_nickel_contract_drifts(&sources);
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());

    match cli.format {
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "mode": "find-nickel-drift",
                "contracts_extracted": report.contracts_extracted,
                "pairs_compared": report.pairs_compared,
                "equivalent_count": report.equivalent_count,
                "strictly_weaker_count": report.strictly_weaker_count,
                "incomparable_count": report.incomparable_count,
                "findings": report.findings,
            });
            let json = serde_json::to_string_pretty(&payload)
                .map_err(|e| format!("failed to serialize nickel drift report: {e}"))?;
            writeln!(out, "{json}").map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human | OutputFormat::Sarif => {
            writeln!(
                out,
                "vein nickel contract drift: {} contracts, {} aligned pairs ({} equivalent, {} strictly-weaker, {} incomparable)",
                report.contracts_extracted,
                report.pairs_compared,
                report.equivalent_count,
                report.strictly_weaker_count,
                report.incomparable_count,
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            for finding in &report.findings {
                writeln!(
                    out,
                    "  [{:?}] {}:{}:{} `{}` ({}) vs canonical {}:{}:{} `{}` ({}) | witness={:?}",
                    finding.relation,
                    finding.drift_repo,
                    finding.drift_path,
                    finding.drift_line,
                    finding.drift_symbol,
                    finding.drift_regex,
                    finding.canonical_repo,
                    finding.canonical_path,
                    finding.canonical_line,
                    finding.canonical_symbol,
                    finding.canonical_regex,
                    finding.witness,
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;

    let high_confidence_weaker = report
        .findings
        .iter()
        .filter(|f| {
            f.relation == vein_core::semantic_drift::DriftRelation::StrictlyWeaker
                && f.high_confidence
        })
        .count();
    if cli.fail_on_weaker_drift && high_confidence_weaker > 0 {
        return Err(format!(
            "--fail-on-weaker-drift: found {high_confidence_weaker} high-confidence strictly-weaker Nickel contract drift finding(s)"
        ));
    }
    Ok(())
}

fn load_fleet_leaf_sources(leaf_repos: &[PathBuf]) -> Result<Vec<FleetLeafSource>, String> {
    let rust_only = BTreeSet::from([SourceLanguage::Rust]);
    let walk_opts = WalkOptions {
        include_tests: false,
        excludes: Vec::new(),
    };
    let mut leaves = Vec::new();
    for leaf_dir in leaf_repos {
        let canonical = canonical_or_self(leaf_dir);
        let repo_name = resolve_repo_name(&canonical);
        let manifests = walk_cargo_manifests(&canonical, &walk_opts)?;
        let mut manifest_map: BTreeMap<SourceKey, String> = BTreeMap::new();
        for (rel_toml, toml_src) in manifests {
            manifest_map.insert((repo_name.clone(), rel_toml), toml_src);
        }
        let ws = WorkspaceGraph::from_manifests(&manifest_map);
        let files = walk_source_files(&canonical, &walk_opts, &rust_only)?;
        for (sf, _) in files {
            let Some(ws_crate) = ws.crate_for_file(&repo_name, &sf.rel_path) else {
                continue;
            };
            let crate_abs = if ws_crate.root_prefix.is_empty() {
                canonical.clone()
            } else {
                canonical.join(ws_crate.root_prefix.trim_end_matches('/'))
            };
            let dep_spec = format!("{{ path = {:?} }}", crate_abs.display().to_string());
            leaves.push(FleetLeafSource {
                crate_name: ws_crate.name.clone(),
                dep_spec,
                rel_path: sf.rel_path,
                source: sf.source,
            });
        }
    }
    Ok(leaves)
}

fn run_consolidate_algo_equiv(cli: &CliArgs) -> Result<(), String> {
    reject_sarif(cli, "--consolidate-algo-equiv")?;
    let rust_only = BTreeSet::from([SourceLanguage::Rust]);
    let walked = walk_cli_repos(cli, &rust_only)?;
    let kiln_excluded_paths = walked.kiln_excludes;

    let mut sources_map: BTreeMap<SourceKey, String> = BTreeMap::new();
    let mut flat_sources: Vec<(String, String, String)> = Vec::new();
    for (_, repo, path, src) in walked.files {
        flat_sources.push((repo.clone(), path.clone(), src.clone()));
        sources_map.insert((repo, path), src);
    }

    let mut manifests_map: BTreeMap<SourceKey, String> = BTreeMap::new();
    let mut repo_roots: BTreeMap<String, PathBuf> = BTreeMap::new();
    let manifest_walk_opts = WalkOptions {
        include_tests: false,
        excludes: walked.excludes,
    };
    let file_cfg = load_file_config(cli)?;
    let shared_name_hint = cli
        .shared_crate_name
        .clone()
        .or_else(|| file_cfg.consolidate.shared_crate_name.clone())
        .unwrap_or_else(|| DEFAULT_SHARED_CRATE_NAME.to_owned());
    let existing_cert_rel = format!("crates/{shared_name_hint}/proofs/EquivCerts.lean");
    for (repo_name, repo_dir) in resolve_repo_names(&cli.repos)? {
        let canonical_dir = canonical_or_self(repo_dir);
        for (rel_path, source) in walk_cargo_manifests(&canonical_dir, &manifest_walk_opts)? {
            manifests_map.insert((repo_name.clone(), rel_path), source);
        }
        if cli.into_existing_crate {
            let cert_abs = canonical_dir.join(&existing_cert_rel);
            if cert_abs.is_file() {
                let existing_cert = fs::read_to_string(&cert_abs).map_err(|e| {
                    format!(
                        "failed to read existing proof certificate {}: {e}",
                        cert_abs.display()
                    )
                })?;
                sources_map.insert(
                    (repo_name.clone(), existing_cert_rel.clone()),
                    existing_cert,
                );
            }
        }
        repo_roots.insert(repo_name, canonical_dir);
    }

    let config = AlgoConsolidateConfig {
        min_nodes: cli.min_tokens.unwrap_or(3),
        min_cluster_size: 2,
        shared_crate_name: shared_name_hint,
        symbol_filter: None,
        inline_private: cli.features.inline_private != PrivateInlineMode::KeepWrappers,
        into_existing_crate: cli.into_existing_crate,
        factor_shared_crate: cli.factor_shared_crate,
        emit_proof_cert: cli.emit_proof_cert,
        emit_witness_tests: cli.emit_witness_tests,
        synthesize_param_bases: cli.synthesize_param_bases,
        canonical_overrides: file_cfg.consolidate.canonical,
        exclude_symbols: file_cfg.consolidate.exclude_symbols.into_iter().collect(),
    };
    let auto_rustfmt = cli.auto_rustfmt || file_cfg.consolidate.auto_rustfmt;
    let diff_ranges = resolve_diff_ranges_by_repo(cli, &repo_roots)?;
    let mut plan = if cli.fleet_leaf_repos.is_empty() {
        plan_algo_consolidation(&sources_map, &manifests_map, &config)?
    } else {
        let fleet_leaves = load_fleet_leaf_sources(&cli.fleet_leaf_repos)?;
        plan_algo_consolidation_against_fleet(&sources_map, &manifests_map, &fleet_leaves, &config)?
    };
    if let Some(ref ranges) = diff_ranges {
        plan.classes.retain(|cls| {
            cls.members
                .iter()
                .any(|m| site_matches_diff_filter(Some(ranges), &m.repo, &m.path, m.line))
        });
    }
    let lean_bin = resolve_lean_binary()?;

    // Kernel-verify EVERY candidate member's Lean 4 equivalence proof (`canonical ≡ member`)
    // before generating any edit: optimistic single bundle first, parallel per-member fallback.
    let mut verified_ids: BTreeSet<String> = BTreeSet::new();
    let total_members: usize = plan.classes.iter().map(|c| c.members.len()).sum();
    if total_members > 0 {
        let bundle_matches = plan.as_bundle_matches();
        let all_sound = bundle_matches.iter().all(|m| {
            m.lean_proof
                .as_deref()
                .is_none_or(|s| check_lean_proof_soundness_tokens(s).is_ok())
        });
        let bundle_ok = if total_members > 1 && all_sound {
            let bundle_src = synthesize_lean_equiv_bundle(&bundle_matches);
            run_lean_probe_source(&lean_bin, &bundle_src, "consolidate-bundle").0
        } else {
            false
        };
        if bundle_ok {
            for cls in &plan.classes {
                for m in &cls.members {
                    verified_ids.insert(m.id.clone());
                }
            }
        } else {
            let jobs: Vec<(String, String)> = plan
                .classes
                .iter()
                .flat_map(|c| {
                    c.members
                        .iter()
                        .map(|m| (m.id.clone(), m.lean_proof.clone()))
                })
                .collect();
            let results: Vec<(String, bool)> = jobs
                .into_par_iter()
                .enumerate()
                .map(|(i, (id, proof))| {
                    let ok = run_lean_probe_source(&lean_bin, &proof, &format!("cons-{i}")).0;
                    (id, ok)
                })
                .collect();
            for (id, ok) in results {
                if ok {
                    verified_ids.insert(id);
                }
            }
        }
    }

    // Opt-in `--adopt-drift`: adopt Lean-certified `strictly-weaker` drift sites that share
    // an exact symbol name with a consolidated canonical class.
    let mut adopted_drift: BTreeMap<String, Vec<DriftSite>> = BTreeMap::new();
    let mut drift_witnesses: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut drift_findings: Vec<SemanticDriftFinding> = Vec::new();
    if cli.adopt_drift {
        let drift_cfg = SemanticDriftConfig {
            min_nodes: config.min_nodes,
            min_similarity: cli.explicit_min_jaccard.unwrap_or(0.55),
        };
        let drift_groups = parallel_index_algo_groups(&flat_sources, drift_cfg.min_nodes);
        let cands = find_semantic_drift_candidates_from_groups(&drift_groups, &drift_cfg);
        drift_findings =
            probe_semantic_drift_candidates(&lean_bin, &cands, &cli.cache, false)?.findings;
        for f in &drift_findings {
            if f.high_confidence
                && f.relation == DriftRelation::StrictlyWeaker
                && !f.shared_names.is_empty()
            {
                adopted_drift
                    .entry(f.canonical_algo_hash.clone())
                    .or_default()
                    .extend(f.drift_sites.iter().cloned());
                if let Some(w) = &f.full_input_witness {
                    drift_witnesses
                        .entry(f.canonical_algo_hash.clone())
                        .or_default()
                        .push(w.clone());
                }
            }
        }
    }

    let built = build_algo_consolidation_edits_with_witnesses(
        &plan,
        &verified_ids,
        &adopted_drift,
        &drift_witnesses,
        &sources_map,
        &manifests_map,
    )?;

    let factored_classes = plan
        .classes
        .iter()
        .filter(|c| c.factored_from.is_some())
        .count();
    let reused_existing_classes = plan.classes.iter().filter(|c| c.reused_existing).count();

    let apply = cli.extract_mode == ExtractMode::Apply;
    let mut apply_outcomes: Vec<serde_json::Value> = Vec::new();
    let mut apply_errors: Vec<String> = Vec::new();
    if apply && !built.edits.is_empty() {
        let mut edits_by_repo: BTreeMap<String, Vec<FileEdit>> = BTreeMap::new();
        for edit in &built.edits {
            edits_by_repo
                .entry(edit.repo.clone())
                .or_default()
                .push(edit.clone());
        }
        for (repo_name, repo_edits) in edits_by_repo {
            let Some(repo_dir) = repo_roots.get(&repo_name) else {
                apply_errors.push(format!("missing repository root for `{repo_name}`"));
                continue;
            };
            let res = apply_edits_to_repo(repo_dir, &repo_name, &repo_edits, &cli.verify_mode);
            if !res.is_ok() {
                apply_errors.push(
                    res.error_message()
                        .unwrap_or("consolidation apply failed")
                        .to_owned(),
                );
            } else if auto_rustfmt {
                let shared_lib = repo_dir
                    .join("crates")
                    .join(&built.shared_crate_name)
                    .join("src/lib.rs");
                if shared_lib.is_file() {
                    let _ = Command::new("rustfmt")
                        .args(["--edition", "2024"])
                        .arg(&shared_lib)
                        .output();
                }
            }
            apply_outcomes.push(res.to_json());
        }
    }

    let mut compiler_lab_report: Option<serde_json::Value> = None;
    let mut triple_kernel_report: Option<vein_core::TripleKernelModuleReport> = None;
    if (cli.verify_compiler_lab || cli.verify_triple_kernel) && apply_errors.is_empty() {
        let Some(cert_rel) = built.proof_cert_path.as_deref() else {
            return Err(
                "--verify-compiler-lab / --verify-triple-kernel require an emitted EquivCerts.lean certificate (do not pass --no-proof-cert)"
                    .to_owned(),
            );
        };
        let Some(cert_abs) = repo_roots
            .values()
            .map(|r| r.join(cert_rel))
            .find(|p| p.is_file())
        else {
            return Err(format!(
                "--verify-compiler-lab / --verify-triple-kernel require `--apply` so `{cert_rel}` exists on disk"
            ));
        };
        if cli.verify_compiler_lab {
            compiler_lab_report = run_compiler_lab_audit(&cert_abs)?;
        }
        if cli.verify_triple_kernel {
            let root = cert_abs
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."));
            triple_kernel_report = Some(triple_kernel::verify_one_lean_file_strict(
                root,
                &cert_abs,
                &vein_core::TripleKernelPolicy::default(),
            )?);
        }
    }

    let mut kamacite_receipt_path: Option<String> = None;
    if let Some(receipt_out) = &cli.emit_kamacite_receipt
        && apply_errors.is_empty()
    {
        let Some(cert_rel) = built.proof_cert_path.as_deref() else {
            return Err(
                "--emit-kamacite-receipt requires an emitted EquivCerts.lean certificate"
                    .to_owned(),
            );
        };
        let Some(cert_abs) = repo_roots
            .values()
            .map(|r| r.join(cert_rel))
            .find(|p| p.is_file())
        else {
            return Err(format!(
                "--emit-kamacite-receipt requires `--apply` so `{cert_rel}` exists on disk"
            ));
        };
        let summary_json = serde_json::json!({
            "shared_crate_name": built.shared_crate_name,
            "consolidated_classes": built.consolidated_classes,
            "lean_verified_members": verified_ids.len(),
            "rewritten_functions": built.rewritten_functions,
            "inlined_wrappers": built.inlined_wrappers,
            "adopted_drift_functions": built.adopted_drift_functions,
            "emitted_witness_tests": built.emitted_witness_tests,
            "drift_findings": drift_findings,
        });
        kamacite_receipt_path = Some(run_kamacite_proof_cert_receipt(
            &cert_abs,
            Some(cert_rel),
            &lean_bin,
            &summary_json,
            compiler_lab_report.as_ref(),
            receipt_out,
        )?);
    }

    if cli.emit_mneme.is_some() || cli.emit_mneme_miner.is_some() {
        let kamacite_blake3 = kamacite_receipt_path
            .as_deref()
            .and_then(|p| file_blake3_hex(Path::new(p)));
        let clab_blake3 = compiler_lab_report.as_ref().and_then(json_blake3_hex);
        let lean_ver = detect_lean_version(&lean_bin);
        let outcomes = [MnemeConsolidationOutcome {
            shared_crate_name: built.shared_crate_name.clone(),
            applied: apply,
            consolidated_classes: built.consolidated_classes,
            lean_verified_members: verified_ids.len(),
            rewritten_functions: built.rewritten_functions,
            adopted_drift_functions: built.adopted_drift_functions,
            proof_cert_path: built.proof_cert_path.clone(),
            kamacite_receipt_blake3: kamacite_blake3.clone(),
            compiler_lab_audit_blake3: clab_blake3.clone(),
            lean_version: lean_ver.clone(),
        }];
        render::emit_mneme_epistemic_outputs(
            cli,
            &EpistemicEmitPayload {
                semantic_drift: &drift_findings,
                consolidation_outcomes: &outcomes,
                lean_verified: !verified_ids.is_empty(),
                lean_version: lean_ver.as_deref(),
                kamacite_receipt_blake3: kamacite_blake3.as_deref(),
                compiler_lab_audit_blake3: clab_blake3.as_deref(),
                ..Default::default()
            },
        )?;
    }

    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --consolidate-algo-equiv".to_owned());
        }
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "mode": "consolidate-algo-equiv",
                "applied": apply,
                "shared_crate_name": built.shared_crate_name,
                "into_existing_crate": cli.into_existing_crate,
                "lean_verified_members": verified_ids.len(),
                "consolidated_classes": built.consolidated_classes,
                "reused_existing_classes": reused_existing_classes,
                "factored_classes": factored_classes,
                "synthesized_base_helpers": built.synthesized_base_helpers,
                "proof_cert_path": built.proof_cert_path,
                "compiler_lab_report": compiler_lab_report,
                "triple_kernel_audit": triple_kernel_report,
                "kamacite_receipt_path": kamacite_receipt_path,
                "emitted_witness_tests": built.emitted_witness_tests,
                "rewritten_functions": built.rewritten_functions,
                "inlined_wrappers": built.inlined_wrappers,
                "adopted_drift_functions": built.adopted_drift_functions,
                "pruned_dead_items": built.pruned_dead_items,
                "touched_crates": built.touched_crates,
                "kiln_excluded_paths": kiln_excluded_paths,
                "drift_findings": drift_findings,
                "unified_diff": built.unified_diff,
                "outcomes": apply_outcomes,
            });
            serde_json::to_writer_pretty(&mut out, &payload)
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            let verb = if apply { "applied" } else { "dry-run" };
            writeln!(
                out,
                "consolidate-algo-equiv ({verb}): shared crate `{}`, {} class(es) ({} reused, {} factored, {} synthesized base), {} function(s) rewritten ({} Lean-verified, {} inlined, {} adopted drift), {} witness test(s), {} dead item(s) pruned across {} crate(s)",
                built.shared_crate_name,
                built.consolidated_classes,
                reused_existing_classes,
                factored_classes,
                built.synthesized_base_helpers,
                built.rewritten_functions,
                verified_ids.len(),
                built.inlined_wrappers,
                built.adopted_drift_functions,
                built.emitted_witness_tests,
                built.pruned_dead_items,
                built.touched_crates.len()
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            if let Some(cert_path) = &built.proof_cert_path {
                writeln!(out, "  proof-cert: {cert_path}")
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if !kiln_excluded_paths.is_empty() {
                writeln!(out, "  kiln-excluded: {}", kiln_excluded_paths.join(", "))
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if !apply && !built.unified_diff.is_empty() {
                write!(out, "{}", built.unified_diff)
                    .map_err(|e| format!("failed to write diff: {e}"))?;
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;

    if !apply_errors.is_empty() {
        return Err(apply_errors.join("; "));
    }
    Ok(())
}

fn run_find_algo_equiv(cli: &CliArgs) -> Result<(), String> {
    fn build_emitted_record(
        match_index: usize,
        left_symbol: &str,
        right_symbol: &str,
        lean_path: Option<String>,
        verus_path: Option<String>,
        verified: Option<bool>,
        error: Option<String>,
    ) -> serde_json::Value {
        let mut obj = serde_json::Map::new();
        obj.insert("match_index".to_owned(), serde_json::json!(match_index));
        obj.insert("left_symbol".to_owned(), serde_json::json!(left_symbol));
        obj.insert("right_symbol".to_owned(), serde_json::json!(right_symbol));
        let mut insert_opt = |key: &str, val: Option<serde_json::Value>| {
            if let Some(v) = val {
                obj.insert(key.to_owned(), v);
            }
        };
        insert_opt("lean_path", lean_path.map(serde_json::Value::String));
        insert_opt("verus_path", verus_path.map(serde_json::Value::String));
        insert_opt("verified", verified.map(serde_json::Value::Bool));
        insert_opt("error", error.map(serde_json::Value::String));
        serde_json::Value::Object(obj)
    }

    if matches!(
        cli.verify_mode,
        VerifyMode::LakeCheck | VerifyMode::TripleKernel
    ) && cli.emit_lean_proofs.is_none()
    {
        return Err(
            "--verify-lake / --verify-triple-kernel with --find-algo-equiv requires --emit-lean-proofs <DIR>"
                .to_owned(),
        );
    }
    let rust_only = BTreeSet::from([SourceLanguage::Rust]);
    let walked = walk_cli_repos(cli, &rust_only)?;
    let diff_ranges = resolve_diff_ranges_by_repo(cli, &walked.repo_roots)?;
    let mut source_lookup: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut sources: Vec<(String, String, String)> = Vec::with_capacity(walked.files.len());
    for (_, repo, path, src) in walked.files {
        source_lookup.insert((repo.clone(), path.clone()), src.clone());
        sources.push((repo, path, src));
    }
    let min_nodes = cli.min_tokens.unwrap_or(5);
    let groups = parallel_index_algo_groups(&sources, min_nodes);
    let mut matches = find_algorithmic_equivalences_from_groups(groups);
    if diff_ranges.is_some() {
        matches.retain(|m| {
            site_matches_diff_filter(
                diff_ranges.as_ref(),
                &m.left_repo,
                &m.left_path,
                m.left_line,
            ) || site_matches_diff_filter(
                diff_ranges.as_ref(),
                &m.right_repo,
                &m.right_path,
                m.right_line,
            )
        });
    }
    let non_syntactic = matches.iter().filter(|m| !m.syntactic_match).count();

    let mut mir_equivalences = Vec::new();
    if !cli.mir_json.is_empty() || cli.use_compiler_lab_mir {
        let mut all_summaries = Vec::new();
        for mir_path in &cli.mir_json {
            let text = fs::read_to_string(mir_path)
                .map_err(|e| format!("failed to read MIR JSON {}: {e}", mir_path.display()))?;
            let parsed = parse_mir_json(&text)
                .map_err(|e| format!("invalid MIR JSON {}: {e}", mir_path.display()))?;
            all_summaries.extend(parsed);
        }
        if cli.use_compiler_lab_mir {
            let extracted = run_compiler_lab_mir_manifests(&walked.repo_roots, &walked.excludes)?;
            all_summaries.extend(extracted);
        }
        mir_equivalences = find_mir_equivalences(&all_summaries);
    }

    let mut emitted_kani_harnesses: Vec<String> = Vec::new();
    if let Some(kani_dir) = &cli.emit_kani_harnesses {
        fs::create_dir_all(kani_dir).map_err(|e| {
            format!(
                "failed to create Kani harness output directory {}: {e}",
                kani_dir.display()
            )
        })?;
        let mut pairs = Vec::new();
        for (idx, m) in matches.iter().enumerate() {
            let Some(left_src) = source_lookup.get(&(m.left_repo.clone(), m.left_path.clone()))
            else {
                continue;
            };
            let Some(right_src) = source_lookup.get(&(m.right_repo.clone(), m.right_path.clone()))
            else {
                continue;
            };
            let Some(harness) = synthesize_kani_equiv_harness_from_sources(
                left_src,
                &m.left_symbol,
                right_src,
                &m.right_symbol,
                64,
            ) else {
                continue;
            };
            let file_name = format!("{:03}_{}.rs", idx + 1, harness.harness_name);
            let out_file = kani_dir.join(&file_name);
            fs::write(&out_file, &harness.rust_source)
                .map_err(|e| format!("failed to write Kani harness {}: {e}", out_file.display()))?;
            emitted_kani_harnesses.push(out_file.to_string_lossy().into_owned());
            pairs.push((m.left_symbol.clone(), m.right_symbol.clone()));
        }
        let manifest_json =
            synthesize_compiler_lab_equiv_manifest("", &emitted_kani_harnesses, &pairs);
        let manifest_path = kani_dir.join("compiler-lab-equiv.json");
        fs::write(&manifest_path, manifest_json).map_err(|e| {
            format!(
                "failed to write compiler-lab manifest {}: {e}",
                manifest_path.display()
            )
        })?;
    }

    let verify_lake = cli.verify_mode == VerifyMode::LakeCheck;
    let verify_triple_kernel = cli.verify_mode == VerifyMode::TripleKernel;
    let mut emitted_proofs: Option<Vec<serde_json::Value>> = None;
    let mut verified_count = 0usize;
    let mut verify_failures: Vec<String> = Vec::new();

    if let Some(out_dir) = &cli.emit_lean_proofs {
        fs::create_dir_all(out_dir).map_err(|e| {
            format!(
                "failed to create Lean proof output directory {}: {e}",
                out_dir.display()
            )
        })?;
        let lean_count = matches.iter().filter(|m| m.lean_proof.is_some()).count();
        let lean_bin = if verify_lake && lean_count > 0 {
            Some(resolve_lean_binary()?)
        } else {
            None
        };

        struct EmittedEntry {
            idx: usize,
            lean_file: Option<PathBuf>,
            lean_path: Option<String>,
            verus_path: Option<String>,
        }

        // Write every emitted `.lean` and `.verus.rs` file first, collecting verification targets.
        let mut emitted_entries: Vec<EmittedEntry> = Vec::new();
        for (idx, m) in matches.iter().enumerate() {
            if m.lean_proof.is_none() && m.vermilion_proof.is_none() {
                continue;
            }
            let stem = format!(
                "{:03}_{}_{}",
                idx + 1,
                sanitize_lean_ident(&m.left_symbol),
                sanitize_lean_ident(&m.right_symbol)
            );
            let mut lean_file_opt = None;
            let mut lean_path_str = None;
            let mut verus_path_str = None;

            if let Some(lean_src) = &m.lean_proof {
                let lean_file = out_dir.join(format!("{stem}.lean"));
                fs::write(&lean_file, lean_src).map_err(|e| {
                    format!("failed to write Lean proof {}: {e}", lean_file.display())
                })?;
                lean_path_str = Some(lean_file.to_string_lossy().into_owned());
                lean_file_opt = Some(lean_file);
            }

            if let Some(verus_src) = &m.vermilion_proof {
                let verus_file = out_dir.join(format!("{stem}.verus.rs"));
                fs::write(&verus_file, verus_src).map_err(|e| {
                    format!(
                        "failed to write Verus proof harness {}: {e}",
                        verus_file.display()
                    )
                })?;
                verus_path_str = Some(verus_file.to_string_lossy().into_owned());
            }

            emitted_entries.push(EmittedEntry {
                idx,
                lean_file: lean_file_opt,
                lean_path: lean_path_str,
                verus_path: verus_path_str,
            });
        }

        // Optimistic single-bundle Lean 4 kernel verification when verifying >1 proofs
        // (imports `Std.Tactic.BVDecide` once instead of N times), with automatic parallel
        // per-file fallback on any bundle failure for exact per-file error attribution.
        let mut per_idx_verify: BTreeMap<usize, Result<(), String>> = BTreeMap::new();
        if let Some(bin) = &lean_bin {
            let bundle_ok = if lean_count > 1 {
                let all_files_sound = matches.iter().all(|m| {
                    m.lean_proof
                        .as_deref()
                        .is_none_or(|src| check_lean_proof_soundness_tokens(src).is_ok())
                });
                if all_files_sound {
                    let bundle_src = synthesize_lean_equiv_bundle(&matches);
                    let bundle_tmp =
                        out_dir.join(format!(".vein_bundle_verify_{}.lean", std::process::id()));
                    let verified_bundle = fs::write(&bundle_tmp, &bundle_src)
                        .ok()
                        .is_some_and(|()| verify_emitted_lean_file(bin, &bundle_tmp).is_ok());
                    let _ = fs::remove_file(&bundle_tmp);
                    verified_bundle
                } else {
                    false
                }
            } else {
                false
            };

            if bundle_ok {
                for entry in &emitted_entries {
                    if entry.lean_file.is_some() {
                        per_idx_verify.insert(entry.idx, Ok(()));
                    }
                }
            } else {
                let lean_jobs: Vec<(usize, PathBuf)> = emitted_entries
                    .iter()
                    .filter_map(|e| e.lean_file.as_ref().map(|p| (e.idx, p.clone())))
                    .collect();
                let results: Vec<(usize, Result<(), String>)> = lean_jobs
                    .into_par_iter()
                    .map(|(idx, path)| (idx, verify_emitted_lean_file(bin, &path)))
                    .collect();
                for (idx, res) in results {
                    per_idx_verify.insert(idx, res);
                }
            }
        } else if verify_triple_kernel && lean_count > 0 {
            let policy = vein_core::TripleKernelPolicy::default();
            for entry in &emitted_entries {
                if let Some(lean_file) = &entry.lean_file {
                    let res =
                        triple_kernel::verify_one_lean_file_strict(out_dir, lean_file, &policy)
                            .map(|_| ());
                    per_idx_verify.insert(entry.idx, res);
                }
            }
        }

        let mut records = Vec::with_capacity(emitted_entries.len());
        for entry in emitted_entries {
            let m = &matches[entry.idx];
            let mut verified = None;
            let mut error = None;
            if let Some(lean_file) = &entry.lean_file
                && let Some(res) = per_idx_verify.remove(&entry.idx)
            {
                match res {
                    Ok(()) => {
                        verified = Some(true);
                        verified_count += 1;
                    }
                    Err(err) => {
                        verified = Some(false);
                        verify_failures.push(format!("{}: {err}", lean_file.display()));
                        error = Some(err);
                    }
                }
            }
            records.push(build_emitted_record(
                entry.idx,
                &m.left_symbol,
                &m.right_symbol,
                entry.lean_path,
                entry.verus_path,
                verified,
                error,
            ));
        }
        emitted_proofs = Some(records);
    }

    if cli.emit_mneme.is_some() || cli.emit_mneme_miner.is_some() {
        render::emit_mneme_epistemic_outputs(
            cli,
            &EpistemicEmitPayload {
                algo_matches: &matches,
                lean_verified: verified_count > 0 && verify_failures.is_empty(),
                ..Default::default()
            },
        )?;
    }

    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            let sarif = render_algo_equiv_sarif(&matches);
            serde_json::to_writer_pretty(&mut out, &sarif)
                .map_err(|e| format!("failed to write SARIF output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Json => {
            let mut obj = serde_json::Map::new();
            obj.insert("mode".to_owned(), serde_json::json!("algo-equiv"));
            obj.insert("match_count".to_owned(), serde_json::json!(matches.len()));
            obj.insert(
                "non_syntactic_count".to_owned(),
                serde_json::json!(non_syntactic),
            );
            obj.insert("matches".to_owned(), serde_json::json!(matches));
            if let Some(records) = &emitted_proofs {
                obj.insert("emitted_proofs".to_owned(), serde_json::json!(records));
                obj.insert(
                    "verified_count".to_owned(),
                    serde_json::json!(verified_count),
                );
            }
            if !mir_equivalences.is_empty() {
                obj.insert(
                    "mir_equivalences".to_owned(),
                    serde_json::json!(mir_equivalences),
                );
            }
            if !emitted_kani_harnesses.is_empty() {
                obj.insert(
                    "emitted_kani_harnesses".to_owned(),
                    serde_json::json!(emitted_kani_harnesses),
                );
            }
            serde_json::to_writer_pretty(&mut out, &serde_json::Value::Object(obj))
                .map_err(|e| format!("failed to write JSON output: {e}"))?;
            writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
        }
        OutputFormat::Human => {
            render::human_algo_equiv(&mut out, &matches, non_syntactic)?;
            if let Some(records) = &emitted_proofs {
                writeln!(
                    out,
                    "  emitted {} proof artifact(s) (verified_count={})",
                    records.len(),
                    verified_count
                )
                .map_err(|e| format!("failed to write output: {e}"))?;
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    if !verify_failures.is_empty() {
        return Err(format!(
            "Lean 4 kernel verification failed for {} emitted proof(s): {}",
            verify_failures.len(),
            verify_failures.join("; ")
        ));
    }
    Ok(())
}

fn run_emit_lean_dumper(out_path: &Path) -> Result<(), String> {
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create parent directory {}: {e}",
                parent.display()
            )
        })?;
    }
    fs::write(out_path, LEAN_ELAB_DUMPER_SCRIPT).map_err(|e| {
        format!(
            "failed to write Lean elaborated-Expr dumper to {}: {e}",
            out_path.display()
        )
    })?;
    let mut out = std::io::stdout().lock();
    writeln!(
        out,
        "wrote Lean 4 elaborated-Expr JSON dumper to {}",
        out_path.display()
    )
    .map_err(|e| format!("failed to write output: {e}"))?;
    Ok(())
}

/// Worker stack size (16 MiB) for Rayon's global thread pool so recursive parsers
/// (`syn::parse_file` and AST visitors) on worker threads never overflow the default 2 MiB stack
/// on deeply nested expressions.
pub(crate) const RAYON_WORKER_STACK_BYTES: usize = 16 * 1024 * 1024;

pub(crate) fn configure_rayon_pool(jobs: Option<usize>) -> Result<(), String> {
    let mut builder = rayon::ThreadPoolBuilder::new().stack_size(RAYON_WORKER_STACK_BYTES);
    if let Some(jobs) = jobs {
        builder = builder.num_threads(jobs);
        builder
            .build_global()
            .map_err(|e| format!("failed to configure {jobs} worker threads: {e}"))?;
    } else {
        // Ignore `ThreadPoolBuildError` if a test or caller already initialized the global pool.
        let _ = builder.build_global();
    }
    Ok(())
}

struct PlannedPass {
    plan: ExtractionPlan,
    original_sources: BTreeMap<SourceKey, String>,
    non_rust_sources: BTreeMap<SourceKey, String>,
}

fn need_unit_graph(cli: &CliArgs) -> bool {
    cli.deps != DepsMode::None
        || cli.plan_shared_libs
        || cli.emit_extract_dag.is_some()
        || cli.features.cross_crate == CrossCrateMode::Enabled
        || cli.features.delegate_deps == DepDelegationMode::Enabled
        || cli.emit_cairn.is_some()
}

/// Load all workspace `Cargo.toml` manifests plus unscanned sibling crate root files
/// (`src/lib.rs`, `src/vein_shared.rs`) so `--cross-crate` can extract into a shared
/// workspace dependency crate even when only a subset of member directories were passed.
fn load_workspace_manifests_and_crate_roots(
    repo_roots: &BTreeMap<String, PathBuf>,
    excludes: &[String],
    original_sources: &mut BTreeMap<SourceKey, String>,
    manifests: &mut BTreeMap<SourceKey, String>,
) -> Result<(), String> {
    let walk_opts = WalkOptions {
        include_tests: false,
        excludes: excludes.to_vec(),
    };
    for (repo, root) in repo_roots {
        for (rel_path, text) in walk_cargo_manifests(root, &walk_opts)? {
            let prefix = rel_path.strip_suffix("Cargo.toml").unwrap_or("");
            for candidate in ["src/lib.rs", "src/vein_shared.rs"] {
                let target_rel = format!("{prefix}{candidate}");
                let target_key = (repo.clone(), target_rel.clone());
                if let std::collections::btree_map::Entry::Vacant(entry) =
                    original_sources.entry(target_key)
                {
                    let disk_path = root.join(&target_rel);
                    if disk_path.is_file()
                        && let Ok(src) = fs::read_to_string(&disk_path)
                    {
                        entry.insert(src);
                    }
                }
            }
            let key = (repo.clone(), rel_path);
            original_sources.insert(key.clone(), text.clone());
            manifests.insert(key, text);
        }
    }
    Ok(())
}

fn plan_pass_extractions(
    cli: &CliArgs,
    scan: &Scan,
    sources: BTreeMap<SourceKey, String>,
    unit_graph: Option<&UnitGraph>,
) -> Result<PlannedPass, String> {
    let extract_cfg = build_extract_config(cli, scan.read_only_repos.clone());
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
        load_workspace_manifests_and_crate_roots(
            &scan.repo_roots,
            &scan.excludes,
            &mut original_sources,
            &mut manifests,
        )?;
    }
    let mut plan = match cli.rust_extraction {
        RustExtraction::Planned => plan_extractions_with_unit_graph(
            &scan.report,
            &original_sources,
            &manifests,
            unit_graph,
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
        &scan.repo_roots,
        &extract_cfg.read_only_repos,
        &mut original_sources,
        &mut plan,
    );
    plan_lean(
        cli,
        &non_rust_sources,
        &scan.repo_roots,
        &extract_cfg.read_only_repos,
        &mut original_sources,
        &mut plan,
    );
    if cli.features.byte_savings == ByteSavingsMode::RequireShrinkage {
        filter_net_additive_actions(&mut plan, &original_sources, &manifests);
    }
    Ok(PlannedPass {
        plan,
        original_sources,
        non_rust_sources,
    })
}

/// Drop any planned action (including non-Rust Nickel/Lean actions) whose post-edit
/// non-whitespace bytes are `>=` pre-edit non-whitespace bytes across affected files.
fn filter_net_additive_actions(
    plan: &mut ExtractionPlan,
    original_sources: &BTreeMap<SourceKey, String>,
    manifests: &BTreeMap<SourceKey, String>,
) {
    plan.actions.retain(|action| {
        vein_core::extract::action_non_ws_byte_delta(action, original_sources, manifests)
            .is_ok_and(|(pre, post)| post < pre)
    });
}

fn build_writable_snapshot(
    repo_roots: &BTreeMap<String, PathBuf>,
    original_sources: &BTreeMap<SourceKey, String>,
    non_rust_sources: &BTreeMap<SourceKey, String>,
) -> BTreeMap<SourceKey, Vec<u8>> {
    let mut files = BTreeMap::new();
    for (key, text) in original_sources.iter().chain(non_rust_sources.iter()) {
        if repo_roots.contains_key(&key.0) {
            files.insert(key.clone(), text.as_bytes().to_vec());
        }
    }
    files
}

fn run_fixpoint_extraction(
    cli: &CliArgs,
    file_cfg: &VeinFileConfig,
    max_passes: usize,
) -> Result<(), String> {
    let mneme_decisions = load_mneme_decisions(cli)?;
    let mut blocked_keys: BTreeSet<String> = BTreeSet::new();
    let mut seen_repo_hashes: BTreeSet<String> = BTreeSet::new();
    let mut modified_files: BTreeSet<SourceKey> = BTreeSet::new();
    let mut pass_summaries: Vec<FixpointPassSummary> = Vec::new();
    let mut cumulative_actions = Vec::new();
    let mut cumulative_outcomes = Vec::new();
    let mut total_plans_applied = 0usize;
    let mut total_plans_rolled_back = 0usize;
    let mut initial_clusters: Option<usize> = None;
    let mut initial_non_ws_bytes: Option<usize> = None;
    let mut fixpoint_status = FixpointStatus::Converged;
    let mut final_scan: Option<Scan> = None;
    let mut final_manual_plans = Vec::new();
    let mut last_pass_mutated_disk = false;

    let fresh_cache_opts = CacheOptions {
        mode: CacheMode::Disabled,
        print_stats: false,
        clear_first: false,
    };

    with_verifier(&cli.verify_mode, |mut verifier| -> Result<(), String> {
        for pass in 1..=max_passes {
            let cache_opts = if pass == 1 {
                cli.cache
            } else {
                fresh_cache_opts
            };
            let mut pass_scan = scan_with_cache(cli, file_cfg, cache_opts)?;
            if let Some(diff_ranges) = resolve_diff_ranges_by_repo(cli, &pass_scan.repo_roots)? {
                filter_report_by_diff(&mut pass_scan.report, &diff_ranges);
            }
            if let Some(filter) = mneme_decisions.as_ref() {
                filter.filter_analysis_report(&mut pass_scan.report);
            }
            if initial_clusters.is_none() {
                initial_clusters = Some(pass_scan.report.clusters.len());
                initial_non_ws_bytes = Some(pass_scan.line_integrity.non_ws_bytes);
            }

            let unit_graph = if need_unit_graph(cli) {
                Some(build_unit_graph(
                    &pass_scan.cargo_metadata_json,
                    &pass_scan.unit2nix_plans,
                    &pass_scan.owned_repo_roots,
                    &pass_scan.repo_roots,
                    &pass_scan.excludes,
                )?)
            } else {
                None
            };

            load_matched_dep_sources(
                &pass_scan.report,
                &pass_scan.dep_roots,
                &mut pass_scan.sources,
                cli.features.delegate_deps == DepDelegationMode::Enabled,
            );

            let pass_sources = std::mem::take(&mut pass_scan.sources);
            let PlannedPass {
                plan,
                original_sources,
                non_rust_sources,
            } = plan_pass_extractions(cli, &pass_scan, pass_sources, unit_graph.as_ref())?;
            final_manual_plans = plan.manual_plans;

            let raw_planned = plan.actions.len();
            let mut snapshot_files = build_writable_snapshot(
                &pass_scan.repo_roots,
                &original_sources,
                &non_rust_sources,
            );
            let before_hash = snapshot_sources_blake3(&snapshot_files);
            seen_repo_hashes.insert(before_hash.clone());

            let mut active_actions = Vec::new();
            let mut blocked_skipped = 0usize;
            for action in plan.actions {
                let key = action_block_key(&action);
                if blocked_keys.contains(&key) {
                    blocked_skipped += 1;
                } else {
                    active_actions.push((key, action));
                }
            }

            if raw_planned == 0 {
                pass_summaries.push(FixpointPassSummary {
                    pass,
                    planned: 0,
                    applied: 0,
                    rolled_back: 0,
                    blocked_skipped: 0,
                });
                fixpoint_status = FixpointStatus::Converged;
                pass_scan.sources = original_sources;
                pass_scan.sources.extend(non_rust_sources);
                final_scan = Some(pass_scan);
                last_pass_mutated_disk = false;
                break;
            }

            if active_actions.is_empty() {
                pass_summaries.push(FixpointPassSummary {
                    pass,
                    planned: raw_planned,
                    applied: 0,
                    rolled_back: 0,
                    blocked_skipped,
                });
                fixpoint_status = FixpointStatus::AllRemainingBlocked;
                pass_scan.sources = original_sources;
                pass_scan.sources.extend(non_rust_sources);
                final_scan = Some(pass_scan);
                last_pass_mutated_disk = false;
                break;
            }

            let active_plan = ExtractionPlan {
                actions: active_actions
                    .iter()
                    .map(|(_, action)| action.clone())
                    .collect(),
                manual_plans: Vec::new(),
            };
            check_non_cargo_verifiers(cli, &active_plan, &pass_scan.repo_roots)?;
            let ctx = ApplyCtx {
                repo_roots: &pass_scan.repo_roots,
                original_sources: &original_sources,
            };
            let outcomes = execute_plan_with_verifier(
                &active_plan,
                cli.extract_mode,
                verifier.as_deref_mut(),
                &ctx,
            );
            if let Some(err) = rollback_failure(&outcomes) {
                return Err(err);
            }

            let mut applied = 0usize;
            let mut rolled_back = 0usize;
            for ((key, mut action), mut outcome) in active_actions.into_iter().zip(outcomes) {
                match &outcome.status {
                    ActionStatus::AppliedVerified | ActionStatus::AppliedUnverified => {
                        applied += 1;
                        for edit in &action.edits {
                            if let Some(root) = pass_scan.repo_roots.get(&edit.repo)
                                && let Ok(disk_bytes) = fs::read(root.join(&edit.path))
                            {
                                let source_key = (edit.repo.clone(), edit.path.clone());
                                let changed = snapshot_files
                                    .get(&source_key)
                                    .is_none_or(|prev| prev != &disk_bytes);
                                if changed {
                                    modified_files.insert(source_key.clone());
                                    snapshot_files.insert(source_key, disk_bytes);
                                }
                            }
                        }
                    }
                    ActionStatus::RolledBack(_) => {
                        rolled_back += 1;
                        blocked_keys.insert(key);
                    }
                    ActionStatus::Failed(_) => {
                        blocked_keys.insert(key);
                    }
                    ActionStatus::DryRun | ActionStatus::RollbackFailed { .. } => {}
                }
                let pass_id = format!("p{pass}-{}", action.id);
                action.id = pass_id.clone();
                outcome.id = pass_id;
                cumulative_actions.push(action);
                cumulative_outcomes.push(outcome);
            }

            total_plans_applied += applied;
            total_plans_rolled_back += rolled_back;
            pass_summaries.push(FixpointPassSummary {
                pass,
                planned: raw_planned,
                applied,
                rolled_back,
                blocked_skipped,
            });

            if applied == 0 {
                fixpoint_status = FixpointStatus::AllRemainingBlocked;
                pass_scan.sources = original_sources;
                pass_scan.sources.extend(non_rust_sources);
                final_scan = Some(pass_scan);
                last_pass_mutated_disk = false;
                break;
            }

            let after_hash = snapshot_sources_blake3(&snapshot_files);
            if after_hash == before_hash {
                fixpoint_status = FixpointStatus::Converged;
                pass_scan.sources = original_sources;
                pass_scan.sources.extend(non_rust_sources);
                final_scan = Some(pass_scan);
                last_pass_mutated_disk = false;
                break;
            }

            if seen_repo_hashes.contains(&after_hash) {
                fixpoint_status = FixpointStatus::AllRemainingBlocked;
                last_pass_mutated_disk = true;
                break;
            }

            if pass == max_passes {
                fixpoint_status = FixpointStatus::MaxPassesReached;
                last_pass_mutated_disk = true;
                break;
            }
        }
        Ok(())
    })?;

    let post_scan = match (last_pass_mutated_disk, final_scan) {
        (false, Some(scan)) => scan,
        _ => {
            let mut rescan = scan_with_cache(cli, file_cfg, fresh_cache_opts)?;
            if let Some(diff_ranges) = resolve_diff_ranges_by_repo(cli, &rescan.repo_roots)? {
                filter_report_by_diff(&mut rescan.report, &diff_ranges);
            }
            if let Some(filter) = mneme_decisions.as_ref() {
                filter.filter_analysis_report(&mut rescan.report);
            }
            if cli.features.explain_diffs == DiffExplanation::Hunks {
                load_matched_dep_sources(
                    &rescan.report,
                    &rescan.dep_roots,
                    &mut rescan.sources,
                    cli.features.delegate_deps == DepDelegationMode::Enabled,
                );
            }
            rescan
        }
    };

    let final_clusters = post_scan.report.clusters.len();
    let final_non_ws_bytes = post_scan.line_integrity.non_ws_bytes;
    let fixpoint_summary = FixpointSummary {
        fixpoint_status,
        passes_executed: pass_summaries.len(),
        total_plans_applied,
        total_plans_rolled_back,
        total_files_modified: modified_files.len(),
        initial_clusters: initial_clusters.unwrap_or(final_clusters),
        final_clusters,
        initial_non_ws_bytes: initial_non_ws_bytes.unwrap_or(final_non_ws_bytes),
        final_non_ws_bytes,
        passes: pass_summaries,
    };

    let unit_graph = if need_unit_graph(cli) {
        Some(build_unit_graph(
            &post_scan.cargo_metadata_json,
            &post_scan.unit2nix_plans,
            &post_scan.owned_repo_roots,
            &post_scan.repo_roots,
            &post_scan.excludes,
        )?)
    } else {
        None
    };

    let shared_lib_bundles = if let Some(ug) = unit_graph.as_ref()
        && (cli.plan_shared_libs
            || cli.emit_extract_dag.is_some()
            || (cli.emit_cairn.is_some() && cli.deps != DepsMode::None))
    {
        Some(plan_shared_lib_bundles(
            &post_scan.report,
            &post_scan.sources,
            ug,
        ))
    } else {
        None
    };
    let output_bundles = shared_lib_bundles
        .as_deref()
        .filter(|_| cli.plan_shared_libs);

    if let Some(out_path) = &cli.emit_mneme {
        render::emit_mneme(cli, &post_scan.report, out_path)?;
    }
    if let Some(miner_out) = &cli.emit_mneme_miner {
        render::emit_mneme_miner_report(cli, &post_scan.report, miner_out)?;
    }
    if let Some(baseline_out) = &cli.save_baseline {
        let snapshot = BaselineSnapshot::from_report(&post_scan.report);
        render::save_baseline(baseline_out, &snapshot)?;
    }
    if let Some(cairn_dir) = &cli.emit_cairn {
        let proposals = if let Some(ug) = unit_graph.as_ref()
            && (cli.plan_shared_libs || cli.deps != DepsMode::None)
        {
            emit_unit_graph_cairn_proposals(
                &post_scan.report,
                ug,
                shared_lib_bundles.as_deref().unwrap_or(&[]),
                cli.max_cairn_proposals,
            )
        } else {
            let all_repos: BTreeSet<&str> =
                post_scan.repo_roots.keys().map(String::as_str).collect();
            let graph =
                build_workspace_graph(&all_repos, &post_scan.repo_roots, &post_scan.excludes)?;
            emit_cairn_proposals(&post_scan.report, Some(&graph), cli.max_cairn_proposals)
        };
        render::emit_cairn_dir(cairn_dir, &proposals)?;
    }
    if let Some(dag_dir) = &cli.emit_extract_dag
        && let Some(ug) = unit_graph.as_ref()
    {
        let bundles = shared_lib_bundles.as_deref().unwrap_or(&[]);
        let repo_root_strings: BTreeMap<String, String> = post_scan
            .repo_roots
            .iter()
            .map(|(name, dir)| {
                let resolved = post_scan
                    .owned_repo_roots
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
        let dag_plan = build_extract_dag(
            &post_scan.report,
            &post_scan.sources,
            ug,
            bundles,
            &repo_root_strings,
            &dag_cfg,
        );
        render::emit_extract_dag_dir(dag_dir, &dag_plan)?;
    }

    let ratchet = if let Some(baseline_path) = &cli.baseline {
        let text = fs::read_to_string(baseline_path)
            .map_err(|e| format!("failed to read baseline {}: {e}", baseline_path.display()))?;
        let baseline = BaselineSnapshot::from_json(&text)
            .map_err(|e| format!("invalid baseline {}: {e}", baseline_path.display()))?;
        Some(diff_against_baseline(
            &baseline,
            &post_scan.report,
            &file_cfg.ratchet,
        ))
    } else {
        None
    };

    let cumulative_plan = ExtractionPlan {
        actions: cumulative_actions,
        manual_plans: final_manual_plans,
    };
    let line_integrity_enforced = file_cfg.ratchet.has_line_integrity_checks();
    let mut out = std::io::stdout().lock();
    match cli.format {
        OutputFormat::Sarif => {
            return Err("--sarif cannot be combined with --extract/--apply".to_owned());
        }
        OutputFormat::Json => render::extraction_fixpoint_json(
            &mut out,
            &FixpointJsonInput {
                mode: cli.extract_mode,
                fixpoint: &fixpoint_summary,
                report: &post_scan.report,
                plan: &cumulative_plan,
                outcomes: &cumulative_outcomes,
                ratchet: ratchet.as_ref(),
                shared_lib_bundles: output_bundles,
            },
        )?,
        OutputFormat::Human => {
            if !(cli.languages.len() == 1 && cli.languages.contains(&SourceLanguage::Rust)) {
                render::human_language_summary(
                    &mut out,
                    &cli.languages,
                    &post_scan.language_counts,
                )?;
            }
            render::human_scan(&mut out, &post_scan.report, post_scan.cross_repo)?;
            if cli.features.explain_diffs == DiffExplanation::Hunks {
                render::human_diff_explanations(&mut out, &post_scan.report, &post_scan.sources)?;
            }
            render::human_workspace_placement(
                &mut out,
                &crate_placements(
                    &post_scan.report,
                    &post_scan.repo_roots,
                    &post_scan.excludes,
                )?,
            )?;
            if let Some(bundles) = output_bundles {
                render::human_shared_lib_bundles(&mut out, bundles)?;
            }
            if let Some(diff) = &ratchet {
                render::human_ratchet(&mut out, diff)?;
            }
            if line_integrity_enforced || !post_scan.line_integrity.passed {
                render::human_line_integrity(&mut out, &post_scan.line_integrity)?;
            }
            render::human_extraction(
                &mut out,
                &cumulative_plan,
                &cumulative_outcomes,
                cli.extract_mode,
            )?;
            render::human_fixpoint(&mut out, &fixpoint_summary)?;
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;

    let mut failures = Vec::new();
    if let Some(diff) = ratchet.as_ref()
        && !diff.passed
    {
        failures.push(format!("baseline ratchet failed: {}", diff.summary));
    }
    if !post_scan.line_integrity.passed {
        failures.push(format!(
            "line-integrity ratchet failed: {}",
            post_scan.line_integrity.summary
        ));
    }
    if !failures.is_empty() {
        return Err(failures.join("; "));
    }
    Ok(())
}

fn run(cli: &CliArgs) -> Result<(), String> {
    validate_mode_flags(cli)?;
    let mode = cli.resolve_mode()?;
    if mode != CliMode::EmitLeanDumper {
        configure_rayon_pool(cli.jobs)?;
    }
    match mode {
        CliMode::EmitLeanDumper => {
            let Some(out_path) = &cli.emit_lean_dumper else {
                return Err("--emit-lean-dumper requires an output path".to_owned());
            };
            return run_emit_lean_dumper(out_path);
        }
        CliMode::ApplyEdits => {
            let Some(edits_path) = &cli.apply_edits else {
                return Err("--apply-edits requires an edits JSON path".to_owned());
            };
            return run_apply_edits(cli, edits_path);
        }
        CliMode::BuildFleetIndex => {
            let Some(out_path) = &cli.build_fleet_index else {
                return Err("--build-fleet-index requires an output path".to_owned());
            };
            return run_build_fleet_index(cli, out_path);
        }
        CliMode::FleetIndex => {
            let Some(index_path) = &cli.fleet_index else {
                return Err("--fleet-index requires an index path".to_owned());
            };
            return run_check_fleet_index(cli, index_path);
        }
        CliMode::EmitNickelContracts => {
            let Some(out_dir) = &cli.emit_nickel_contracts else {
                return Err("--emit-nickel-contracts requires an output directory".to_owned());
            };
            return run_emit_nickel_contracts(cli, out_dir);
        }
        CliMode::CheckSchemaDrift => return run_check_schema_drift(cli),
        CliMode::AuditArch => return run_audit_arch(cli),
        CliMode::FixAllDrift => return run_fix_all_drift(cli),
        CliMode::CheckRustNickelDrift => return run_check_rust_nickel_drift(cli),
        CliMode::FindAlgoEquiv => return run_find_algo_equiv(cli),
        CliMode::FindSemanticDrift => return run_find_semantic_drift(cli),
        CliMode::FindNickelDrift => return run_find_nickel_drift(cli),
        CliMode::ConsolidateAlgoEquiv => return run_consolidate_algo_equiv(cli),
        CliMode::VerifyTripleKernel => return run_verify_triple_kernel(cli),
        CliMode::Scan => {}
    }
    if let Some(target) = &cli.extract_nickel {
        validate_nickel_target(target).map_err(|e| format!("--extract-nickel: {e}"))?;
    }
    if let Some(target) = &cli.extract_lean {
        validate_lean_target(target).map_err(|e| format!("--extract-lean: {e}"))?;
    }

    let file_cfg = load_file_config(cli)?;
    if let FixpointMode::Enabled { max_passes } = cli.fixpoint {
        return run_fixpoint_extraction(cli, &file_cfg, max_passes);
    }
    let Scan {
        mut report,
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
        line_integrity,
    } = scan(cli, &file_cfg)?;
    if let Some(diff_ranges) = resolve_diff_ranges_by_repo(cli, &repo_roots)? {
        filter_report_by_diff(&mut report, &diff_ranges);
    }
    if let Some(filter) = load_mneme_decisions(cli)? {
        filter.filter_analysis_report(&mut report);
    }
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
    if let Some(miner_out) = &cli.emit_mneme_miner {
        render::emit_mneme_miner_report(cli, &report, miner_out)?;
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

    let line_integrity_enforced = file_cfg.ratchet.has_line_integrity_checks();
    let check_ratchet_passed =
        |diff: Option<&vein_core::ratchet::RatchetDiff>| -> Result<(), String> {
            let mut failures = Vec::new();
            if let Some(diff) = diff
                && !diff.passed
            {
                failures.push(format!("baseline ratchet failed: {}", diff.summary));
            }
            if !line_integrity.passed {
                failures.push(format!(
                    "line-integrity ratchet failed: {}",
                    line_integrity.summary
                ));
            }
            if !failures.is_empty() {
                return Err(failures.join("; "));
            }
            Ok(())
        };
    let render_human_sections = |out: &mut std::io::StdoutLock<'_>,
                                 diff_sources: &BTreeMap<SourceKey, String>|
     -> Result<(), String> {
        print_languages(out)?;
        render::human_scan(out, &report, cross_repo)?;
        if cli.features.explain_diffs == DiffExplanation::Hunks {
            render::human_diff_explanations(out, &report, diff_sources)?;
        }
        render::human_workspace_placement(
            out,
            &crate_placements(&report, &repo_roots, &excludes)?,
        )?;
        if let Some(bundles) = output_bundles {
            render::human_shared_lib_bundles(out, bundles)?;
        }
        if let Some(diff) = &ratchet {
            render::human_ratchet(out, diff)?;
        }
        if line_integrity_enforced || !line_integrity.passed {
            render::human_line_integrity(out, &line_integrity)?;
        }
        Ok(())
    };

    let mut out = std::io::stdout().lock();
    if cli.extract_mode == ExtractMode::Off {
        if cli.emit_store_promotions {
            let manifest = build_store_promotion_manifest(&report, &sources, &language_counts);
            if let Some(ca_dir) = ca_store::resolve_ca_store_dir(cli.ca_store.as_deref()) {
                let mut buf = Vec::new();
                render::store_promotions_json(&mut buf, &manifest)?;
                let store = ca_store::CaDiskStore::open(ca_dir)?;
                store.put_artifact_ref(
                    vein_core::CaArtifactKind::StorePromotions,
                    vein_core::STORE_PROMOTIONS_SCHEMA_V1,
                    &buf,
                )?;
                out.write_all(&buf)
                    .map_err(|e| format!("failed to write output: {e}"))?;
            } else {
                render::store_promotions_json(&mut out, &manifest)?;
            }
            out.flush()
                .map_err(|e| format!("failed to flush output: {e}"))?;
            return check_ratchet_passed(ratchet.as_ref());
        }
        if cli.next_target {
            let scorecard = build_subtractive_scorecard_with_integrity(
                &report,
                ratchet.as_ref(),
                Some(&line_integrity),
                line_integrity_enforced,
            );
            match cli.format {
                OutputFormat::Json => render::next_target_json(&mut out, &scorecard)?,
                OutputFormat::Human | OutputFormat::Sarif => {
                    render::human_next_target(&mut out, &scorecard)?
                }
            }
            out.flush()
                .map_err(|e| format!("failed to flush output: {e}"))?;
            return check_ratchet_passed(ratchet.as_ref());
        }
        if cli.scorecard {
            let scorecard = build_subtractive_scorecard_with_integrity(
                &report,
                ratchet.as_ref(),
                Some(&line_integrity),
                line_integrity_enforced,
            );
            match cli.format {
                OutputFormat::Json => render::scorecard_json(&mut out, &scorecard)?,
                OutputFormat::Human | OutputFormat::Sarif => {
                    render::human_scorecard(&mut out, &scorecard)?
                }
            }
            out.flush()
                .map_err(|e| format!("failed to flush output: {e}"))?;
            return check_ratchet_passed(ratchet.as_ref());
        }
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
                render_human_sections(&mut out, &sources)?;
            }
        }
        out.flush()
            .map_err(|e| format!("failed to flush output: {e}"))?;
        return check_ratchet_passed(ratchet.as_ref());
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
        load_workspace_manifests_and_crate_roots(
            &repo_roots,
            &excludes,
            &mut original_sources,
            &mut manifests,
        )?;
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
    plan_lean(
        cli,
        &non_rust_sources,
        &repo_roots,
        &extract_cfg.read_only_repos,
        &mut original_sources,
        &mut plan,
    );
    check_non_cargo_verifiers(cli, &plan, &repo_roots)?;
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
            render_human_sections(&mut out, &explained_sources)?;
            render::human_extraction(&mut out, &plan, &outcomes, cli.extract_mode)?;
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    if let Some(err) = rollback_failure(&outcomes) {
        return Err(err);
    }
    check_ratchet_passed(ratchet.as_ref())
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
