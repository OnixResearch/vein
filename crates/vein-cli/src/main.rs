//! Thin CLI adapter for `vein-core`.
//!
//! Usage:
//!   vein [--json | --sarif] [--include-same-repo | --cross-repo-only] [--lang LIST]
//!        [--extract | --fix] [--apply] [--verify] [--verify-cmd CMD] [--extract-to REL_PATH]
//!        [--extract-nickel REL_PATH]
//!        [--parameterize | --parameterize-closures] [--max-params N] [--semantic]
//!        [--extract-methods | --extract-traits] [--extract-blocks] [--inline-private]
//!        [--inline-cross-file] [--cross-crate] [--blocks] [--explain-diffs]
//!        [--min-jaccard F] [--min-containment F] [--max-matches N] [--min-tokens N]
//!        [--include-tests] [--exclude GLOB]... [--jobs N] [--no-cache] [--cache-stats]
//!        [--clear-cache] [--config PATH] [--save-baseline PATH] [--baseline PATH]
//!        [--emit-cairn DIR [--max-cairn-proposals N]]
//!        [--emit-mneme PATH --base-rev HEX --scope CLASS:LOCAL --idempotency-key KEY]
//!        <REPO_DIR>...
//!   vein mcp      (read-only MCP stdio server; scan a directory named `mcp` as `./mcp`)
//!
//! Modules: [`cli`] (argument parsing), [`walk`] (repository traversal), [`cache`]
//! (incremental extraction cache), [`runner`] (apply/verify/rollback), [`render`]
//! (human & JSON output), [`mcp`] (MCP server).

mod cache;
mod cli;
// Wired into CLI in Stage 2; compiled, linted, and tested via test target in Stage 1.
#[cfg(test)]
mod deps;
mod mcp;
mod render;
mod runner;
mod walk;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use vein_core::cairn::emit_cairn_proposals;
use vein_core::config::VeinFileConfig;
use vein_core::extract::{
    AutoParameterize, BlockExtractionPolicy, CreateSharedCratePolicy, CrossCrateExtraction,
    DEFAULT_NICKEL_MIN_TOKENS, ExtractConfig, ExtractionActionKind, ExtractionPlan,
    ManualPlanReason, MethodExtraction, NickelExtractConfig, PrivateInlinePolicy,
    SemanticInferencePolicy, SourceKey, plan_extractions_with_workspace, plan_nickel_extractions,
    validate_nickel_target,
};
use vein_core::index::{AnalysisConfig, AnalysisReport, BlockDetectionPolicy};
use vein_core::ratchet::{BaselineSnapshot, diff_against_baseline};
use vein_core::workspace::WorkspaceGraph;
use vein_core::{Analyzer, CrossRepoPolicy, SourceLanguage, TestPolicy};

use crate::cache::{CacheKey, ScanCache};
use crate::cli::{
    BlockDetection, BlockExtractionMode, CliArgs, CrossCrateMode, DiffExplanation, ExtractMode,
    MethodExtractionMode, OutputFormat, ParameterizeMode, PrivateInlineMode, RustExtraction,
    SemanticMode, VerifyMode,
};
use crate::render::{CratePlacements, LanguageCounts};
use crate::runner::{ActionOutcome, ActionStatus, ApplyCtx, execute_plan};
use crate::walk::{WalkOptions, resolve_repo_name, walk_cargo_manifests, walk_source_files};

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
    repo_roots: BTreeMap<String, PathBuf>,
    /// Captured sources of every scanned language, keyed by `(repo, rel_path)`.
    sources: BTreeMap<SourceKey, String>,
    /// Files indexed per language.
    language_counts: LanguageCounts,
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
    VeinFileConfig::parse_toml(&text)
        .map_err(|e| format!("invalid config {}: {e}", path.display()))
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
        || cli.features.explain_diffs == DiffExplanation::Hunks;

    let repos = resolve_repo_names(&cli.repos)?;
    let mut cache = ScanCache::open(
        &cli.cache,
        CacheKey::with_blocks(cfg.min_fn_tokens, cfg.min_file_tokens, min_block_tokens),
    )?;
    let cross_repo = cfg.cross_repo;
    let mut analyzer = Analyzer::new(cfg);
    let mut repo_roots = BTreeMap::new();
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
        repo_roots.insert(repo_name, repo_dir.clone());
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
    }
    let report = file_cfg.filter_report_for_policy(analyzer.finish(), cross_repo);
    Ok(Scan {
        report,
        cross_repo,
        excludes,
        repo_roots,
        sources,
        language_counts,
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

fn build_extract_config(cli: &CliArgs) -> ExtractConfig {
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
    let block_extraction = match cli.features.block_extraction {
        BlockExtractionMode::Off => BlockExtractionPolicy::Disabled,
        BlockExtractionMode::SameFileHelpers => BlockExtractionPolicy::Enabled,
    };
    let semantic_inference = match cli.features.semantic {
        SemanticMode::Off => SemanticInferencePolicy::Disabled,
        SemanticMode::LocalInference => SemanticInferencePolicy::Enabled,
    };
    ExtractConfig {
        extract_to: cli.extract_to.clone(),
        auto_parameterize,
        method_extraction,
        inline_private,
        cross_crate,
        block_extraction,
        semantic_inference,
        read_only_repos: BTreeSet::new(),
        create_shared_crate: CreateSharedCratePolicy::Disabled,
    }
}

/// Plan `--extract-nickel` over the scanned `.ncl` sources and merge it into `plan`,
/// adding those sources to `original_sources` so the runner checks and restores them.
fn plan_nickel(
    cli: &CliArgs,
    non_rust_sources: &BTreeMap<SourceKey, String>,
    original_sources: &mut BTreeMap<SourceKey, String>,
    plan: &mut ExtractionPlan,
) {
    let Some(target) = &cli.extract_nickel else {
        return;
    };
    let ncl_sources: BTreeMap<SourceKey, String> = non_rust_sources
        .iter()
        .filter(|((_, path), _)| SourceLanguage::from_path(path) == Some(SourceLanguage::Nickel))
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
        sources,
        language_counts,
    } = scan(cli, &file_cfg)?;
    let print_languages = |out: &mut std::io::StdoutLock<'_>| {
        if cli.languages.len() == 1 && cli.languages.contains(&SourceLanguage::Rust) {
            return Ok(());
        }
        render::human_language_summary(out, &cli.languages, &language_counts)
    };

    if let Some(out_path) = &cli.emit_mneme {
        render::emit_mneme(cli, &report, out_path)?;
    }
    if let Some(baseline_out) = &cli.save_baseline {
        let snapshot = BaselineSnapshot::from_report(&report);
        render::save_baseline(baseline_out, &snapshot)?;
    }
    if let Some(cairn_dir) = &cli.emit_cairn {
        let all_repos: BTreeSet<&str> = repo_roots.keys().map(String::as_str).collect();
        let graph = build_workspace_graph(&all_repos, &repo_roots, &excludes)?;
        let proposals = emit_cairn_proposals(&report, Some(&graph), cli.max_cairn_proposals);
        render::emit_cairn_dir(cairn_dir, &proposals)?;
    }

    let ratchet = if let Some(baseline_path) = &cli.baseline {
        let text = fs::read_to_string(baseline_path).map_err(|e| {
            format!(
                "failed to read baseline {}: {e}",
                baseline_path.display()
            )
        })?;
        let baseline = BaselineSnapshot::from_json(&text)
            .map_err(|e| format!("invalid baseline {}: {e}", baseline_path.display()))?;
        Some(diff_against_baseline(&baseline, &report, &file_cfg.ratchet))
    } else {
        None
    };

    let mut out = std::io::stdout().lock();
    if cli.extract_mode == ExtractMode::Off {
        match cli.format {
            OutputFormat::Sarif => render::sarif_json(&mut out, &report)?,
            OutputFormat::Json => {
                if let Some(diff) = &ratchet {
                    render::ratchet_json(&mut out, &report, diff)?;
                } else {
                    render::report_json(&mut out, &report)?;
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

    let extract_cfg = build_extract_config(cli);
    let mut manifests = BTreeMap::new();
    // Non-Rust sources stay out of the Rust-only planner and rewriter: their clones remain
    // in the report (and `--explain-diffs`) but are never auto-extracted.
    let (non_rust_sources, mut original_sources): (BTreeMap<SourceKey, String>, _) = sources
        .into_iter()
        .partition(|((_, path), _)| is_non_rust_source(path));
    if extract_cfg.cross_crate == CrossCrateExtraction::Enabled {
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
        RustExtraction::Planned => {
            plan_extractions_with_workspace(&report, &original_sources, &manifests, &extract_cfg)
        }
        RustExtraction::Skipped => ExtractionPlan {
            actions: Vec::new(),
            manual_plans: Vec::new(),
        },
    };
    label_non_rust_manual_plans(&mut plan);
    plan_nickel(cli, &non_rust_sources, &mut original_sources, &mut plan);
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
