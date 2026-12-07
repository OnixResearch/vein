//! Thin CLI adapter for `vein-core`.
//!
//! Usage:
//!   vein [--json] [--include-same-repo | --cross-repo-only] [--extract | --fix] [--apply]
//!        [--verify] [--verify-cmd CMD] [--extract-to REL_PATH] [--min-jaccard F]
//!        [--min-containment F] [--max-matches N] [--min-tokens N] [--include-tests]
//!        [--exclude GLOB]... [--jobs N] [--no-cache] [--cache-stats] [--clear-cache]
//!        [--emit-mneme PATH --base-rev HEX --scope CLASS:LOCAL --idempotency-key KEY]
//!        <REPO_DIR>...
//!   vein mcp      (read-only MCP stdio server; scan a directory named `mcp` as `./mcp`)
//!
//! Modules: [`cli`] (argument parsing), [`walk`] (repository traversal), [`cache`]
//! (incremental extraction cache), [`runner`] (apply/verify/rollback), [`render`]
//! (human & JSON output), [`mcp`] (MCP server).

mod cache;
mod cli;
mod mcp;
mod render;
mod runner;
mod walk;

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use vein_core::extract::{
    AutoParameterize, ExtractConfig, MethodExtraction, PrivateInlinePolicy, SourceKey,
    plan_extractions,
};
use vein_core::index::{AnalysisConfig, AnalysisReport, BlockDetectionPolicy};
use vein_core::workspace::WorkspaceGraph;
use vein_core::{Analyzer, TestPolicy};

use crate::cache::{CacheKey, ScanCache};
use crate::cli::{
    BlockDetection, CliArgs, DiffExplanation, ExtractMode, MethodExtractionMode, OutputFormat,
    ParameterizeMode, PrivateInlineMode,
};
use crate::render::CratePlacements;
use crate::runner::{ActionOutcome, ActionStatus, ApplyCtx, execute_plan};
use crate::walk::{WalkOptions, resolve_repo_name, walk_cargo_manifests, walk_rs_files};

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
    repo_roots: BTreeMap<String, PathBuf>,
    sources: BTreeMap<SourceKey, String>,
}

fn scan(cli: &CliArgs) -> Result<Scan, String> {
    let mut cfg = AnalysisConfig {
        cross_repo: cli.resolved_cross_repo_policy(),
        test_policy: if cli.include_tests {
            TestPolicy::IncludeTests
        } else {
            TestPolicy::ExcludeTests
        },
        min_jaccard: cli.min_jaccard,
        min_containment: cli.min_containment,
        max_matches: cli.max_matches,
        ..Default::default()
    };
    if let Some(min_tokens) = cli.min_tokens {
        cfg.min_fn_tokens = min_tokens;
    }
    let min_block_tokens = match cli.features.blocks {
        BlockDetection::Off => None,
        BlockDetection::SubFunctionBlocks => {
            let threshold = cli.min_tokens.unwrap_or(20);
            cfg.block_detection = BlockDetectionPolicy::Enabled {
                min_block_tokens: threshold,
            };
            Some(threshold)
        }
    };
    let walk_opts = WalkOptions {
        include_tests: cli.include_tests,
        excludes: cli.excludes.clone(),
    };
    let capture_sources = cli.extract_mode != ExtractMode::Off
        || cli.features.explain_diffs == DiffExplanation::Hunks;

    let repos = resolve_repo_names(&cli.repos)?;
    let mut cache = ScanCache::open(
        &cli.cache,
        CacheKey::with_blocks(cfg.min_fn_tokens, cfg.min_file_tokens, min_block_tokens),
    )?;
    let mut analyzer = Analyzer::new(cfg);
    let mut repo_roots = BTreeMap::new();
    let mut sources = BTreeMap::new();
    for (repo_name, repo_dir) in repos {
        let files = walk_rs_files(repo_dir, &walk_opts)?;
        cache.ingest_files(&mut analyzer, &repo_name, &files);
        if capture_sources {
            for file in files {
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
    Ok(Scan {
        report: analyzer.finish(),
        repo_roots,
        sources,
    })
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
    let mut manifests = BTreeMap::new();
    let walk_opts = WalkOptions {
        include_tests: false,
        excludes: excludes.to_vec(),
    };
    let repos: BTreeSet<&str> = same_repo.iter().map(|m| m.left.repo.as_str()).collect();
    for repo in repos {
        let Some(root) = repo_roots.get(repo) else {
            continue;
        };
        for (rel_path, text) in walk_cargo_manifests(root, &walk_opts)? {
            manifests.insert((repo.to_owned(), rel_path), text);
        }
    }
    let graph = WorkspaceGraph::from_manifests(&manifests);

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

fn build_extract_config(cli: &CliArgs) -> ExtractConfig {
    let auto_parameterize = match cli.features.parameterize {
        ParameterizeMode::Off => AutoParameterize::Disabled,
        ParameterizeMode::Enabled { max_params } => AutoParameterize::Enabled { max_params },
    };
    let method_extraction = match cli.features.method_extraction {
        MethodExtractionMode::Off => MethodExtraction::Disabled,
        MethodExtractionMode::SameImplDelegate => MethodExtraction::SameImplDelegate,
    };
    let inline_private = match cli.features.inline_private {
        PrivateInlineMode::KeepWrappers => PrivateInlinePolicy::KeepWrappers,
        PrivateInlineMode::InlineSingleFilePrivate => PrivateInlinePolicy::InlineSingleFilePrivate,
    };
    ExtractConfig {
        extract_to: cli.extract_to.clone(),
        auto_parameterize,
        method_extraction,
        inline_private,
    }
}

fn run(cli: &CliArgs) -> Result<(), String> {
    if let Some(jobs) = cli.jobs {
        rayon::ThreadPoolBuilder::new()
            .num_threads(jobs)
            .build_global()
            .map_err(|e| format!("failed to configure {jobs} worker threads: {e}"))?;
    }

    let Scan {
        report,
        repo_roots,
        sources,
    } = scan(cli)?;
    if let Some(out_path) = &cli.emit_mneme {
        render::emit_mneme(cli, &report, out_path)?;
    }

    let cross_repo = cli.resolved_cross_repo_policy();
    let mut out = std::io::stdout().lock();
    if cli.extract_mode == ExtractMode::Off {
        match cli.format {
            OutputFormat::Json => render::report_json(&mut out, &report)?,
            OutputFormat::Human => {
                render::human_scan(&mut out, &report, cross_repo)?;
                if cli.features.explain_diffs == DiffExplanation::Hunks {
                    render::human_diff_explanations(&mut out, &report, &sources)?;
                }
                render::human_workspace_placement(
                    &mut out,
                    &crate_placements(&report, &repo_roots, &cli.excludes)?,
                )?;
            }
        }
        return out
            .flush()
            .map_err(|e| format!("failed to flush output: {e}"));
    }

    let extract_cfg = build_extract_config(cli);
    let plan = plan_extractions(&report, &sources, &extract_cfg);
    let ctx = ApplyCtx {
        repo_roots: &repo_roots,
        original_sources: &sources,
    };
    let outcomes = execute_plan(&plan, cli.extract_mode, &cli.verify_mode, &ctx);

    match cli.format {
        OutputFormat::Json => {
            render::extraction_json(&mut out, cli.extract_mode, &report, &plan, &outcomes)?
        }
        OutputFormat::Human => {
            render::human_scan(&mut out, &report, cross_repo)?;
            if cli.features.explain_diffs == DiffExplanation::Hunks {
                render::human_diff_explanations(&mut out, &report, &sources)?;
            }
            render::human_workspace_placement(
                &mut out,
                &crate_placements(&report, &repo_roots, &cli.excludes)?,
            )?;
            render::human_extraction(&mut out, &plan, &outcomes, cli.extract_mode)?;
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    rollback_failure(&outcomes).map_or(Ok(()), Err)
}
