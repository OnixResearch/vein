//! Thin CLI adapter for `vein-core`.
//!
//! Usage:
//!   vein [--json] [--include-same-repo | --cross-repo-only] [--extract | --fix] [--apply]
//!        [--verify] [--verify-cmd CMD] [--extract-to REL_PATH] [--min-jaccard F]
//!        [--min-containment F] [--max-matches N] [--min-tokens N] [--include-tests]
//!        [--exclude GLOB]... [--jobs N]
//!        [--emit-mneme PATH --base-rev HEX --scope CLASS:LOCAL --idempotency-key KEY]
//!        <REPO_DIR>...
//!
//! Modules: [`cli`] (argument parsing), [`walk`] (repository traversal), [`runner`]
//! (apply/verify/rollback), [`render`] (human & JSON output).

mod cli;
mod render;
mod runner;
mod walk;

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use vein_core::extract::{ExtractConfig, SourceKey, plan_extractions};
use vein_core::index::{AnalysisConfig, AnalysisReport};
use vein_core::{Analyzer, TestPolicy};

use crate::cli::{CliArgs, ExtractMode, OutputFormat};
use crate::runner::{ActionOutcome, ActionStatus, ApplyCtx, execute_plan};
use crate::walk::{WalkOptions, resolve_repo_name, walk_rs_files};

fn main() -> ExitCode {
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
    let walk_opts = WalkOptions {
        include_tests: cli.include_tests,
        excludes: cli.excludes.clone(),
    };
    let capture_sources = cli.extract_mode != ExtractMode::Off;

    let repos = resolve_repo_names(&cli.repos)?;
    let mut analyzer = Analyzer::new(cfg);
    let mut repo_roots = BTreeMap::new();
    let mut sources = BTreeMap::new();
    for (repo_name, repo_dir) in repos {
        for file in walk_rs_files(repo_dir, &walk_opts)? {
            analyzer.ingest_source(&repo_name, &file.rel_path, &file.source);
            if capture_sources {
                sources.insert((repo_name.clone(), file.rel_path), file.source);
            }
        }
        repo_roots.insert(repo_name, repo_dir.clone());
    }
    Ok(Scan {
        report: analyzer.finish(),
        repo_roots,
        sources,
    })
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
            OutputFormat::Human => render::human_scan(&mut out, &report, cross_repo)?,
        }
        return out
            .flush()
            .map_err(|e| format!("failed to flush output: {e}"));
    }

    let extract_cfg = ExtractConfig {
        extract_to: cli.extract_to.clone(),
        ..ExtractConfig::default()
    };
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
            render::human_extraction(&mut out, &plan, &outcomes, cli.extract_mode)?;
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))?;
    rollback_failure(&outcomes).map_or(Ok(()), Err)
}
