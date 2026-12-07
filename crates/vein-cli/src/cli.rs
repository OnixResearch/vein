//! Command-line parsing (`clap` derive) and the resolved domain configuration.

use std::path::PathBuf;

use clap::Parser;
use vein_core::CrossRepoPolicy;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputFormat {
    Human,
    Json,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtractMode {
    Off,
    DryRun,
    Apply,
}

impl ExtractMode {
    pub fn as_str(self) -> &'static str {
        match self {
            ExtractMode::Off => "off",
            ExtractMode::DryRun => "dry-run",
            ExtractMode::Apply => "apply",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyMode {
    Off,
    CargoCheck,
    CustomCommand(String),
}

/// Raw `clap` surface; converted into [`CliArgs`] so the rest of the CLI only sees
/// resolved enums instead of flag combinations.
#[derive(Debug, Parser)]
#[command(
    name = "vein",
    version,
    about = "Cross-repo Rust structural similarity and earned-abstraction seam finder",
    args_override_self = true
)]
struct RawArgs {
    /// Emit machine-readable JSON instead of the human report.
    #[arg(long)]
    json: bool,
    /// Match clones inside the same repository (default for a single repo).
    #[arg(long, overrides_with = "cross_repo_only")]
    include_same_repo: bool,
    /// Only report seams spanning different repositories (default for 2+ repos).
    #[arg(long, overrides_with = "include_same_repo")]
    cross_repo_only: bool,
    /// Plan extractions (dry-run unless `--apply`).
    #[arg(long, visible_alias = "fix")]
    extract: bool,
    /// Write planned extraction edits to disk.
    #[arg(long)]
    apply: bool,
    /// Verify applied edits with `cargo check --all-targets`, rolling back failures.
    #[arg(long)]
    verify: bool,
    /// Verify applied edits with a custom shell command instead of `cargo check`.
    #[arg(long, value_name = "CMD")]
    verify_cmd: Option<String>,
    /// Crate-relative module path for cross-file same-crate extractions.
    #[arg(long, value_name = "REL_PATH")]
    extract_to: Option<String>,
    #[arg(long, value_name = "F", default_value_t = 0.30)]
    min_jaccard: f64,
    #[arg(long, value_name = "F", default_value_t = 0.55)]
    min_containment: f64,
    #[arg(long, value_name = "N", default_value_t = 40)]
    max_matches: usize,
    /// Minimum normalized tokens for a function to be indexed.
    #[arg(long, value_name = "N")]
    min_tokens: Option<usize>,
    /// Include `tests/`, `benches/`, `examples/`, and `fixtures/` directories.
    #[arg(long)]
    include_tests: bool,
    /// Exclude paths matching a gitignore-style glob (repeatable).
    #[arg(long, value_name = "GLOB")]
    exclude: Vec<String>,
    /// Cap the number of worker threads.
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u16).range(1..))]
    jobs: Option<u16>,
    /// Write a Mneme workspace command JSON to PATH.
    #[arg(long, value_name = "PATH")]
    emit_mneme: Option<PathBuf>,
    #[arg(long, value_name = "HEX", default_value = "")]
    base_rev: String,
    #[arg(
        long,
        value_name = "CLASS:LOCAL",
        default_value = "project:onix-engineering"
    )]
    scope: String,
    #[arg(long, value_name = "KEY", default_value = "vein-scan-1")]
    idempotency_key: String,
    /// Repository directories to scan.
    #[arg(value_name = "REPO_DIR", required = true)]
    repos: Vec<PathBuf>,
}

/// Fully resolved CLI configuration.
#[derive(Debug)]
pub struct CliArgs {
    pub repos: Vec<PathBuf>,
    pub format: OutputFormat,
    pub cross_repo: Option<CrossRepoPolicy>,
    pub extract_mode: ExtractMode,
    pub verify_mode: VerifyMode,
    pub extract_to: Option<String>,
    pub min_jaccard: f64,
    pub min_containment: f64,
    pub max_matches: usize,
    pub min_tokens: Option<usize>,
    pub include_tests: bool,
    pub excludes: Vec<String>,
    pub jobs: Option<usize>,
    pub emit_mneme: Option<PathBuf>,
    pub base_rev: String,
    pub scope: String,
    pub idempotency_key: String,
}

impl CliArgs {
    pub fn resolved_cross_repo_policy(&self) -> CrossRepoPolicy {
        let default_policy = if self.repos.len() == 1 {
            CrossRepoPolicy::IncludeSameRepo
        } else {
            CrossRepoPolicy::CrossRepoOnly
        };
        self.cross_repo.unwrap_or(default_policy)
    }
}

impl From<RawArgs> for CliArgs {
    fn from(raw: RawArgs) -> Self {
        let cross_repo = if raw.include_same_repo {
            Some(CrossRepoPolicy::IncludeSameRepo)
        } else if raw.cross_repo_only {
            Some(CrossRepoPolicy::CrossRepoOnly)
        } else {
            None
        };
        let extract_mode = if raw.apply {
            ExtractMode::Apply
        } else if raw.extract || raw.extract_to.is_some() {
            ExtractMode::DryRun
        } else {
            ExtractMode::Off
        };
        let verify_mode = match raw.verify_cmd {
            Some(cmd) => VerifyMode::CustomCommand(cmd),
            None if raw.verify => VerifyMode::CargoCheck,
            None => VerifyMode::Off,
        };
        Self {
            repos: raw.repos,
            format: if raw.json {
                OutputFormat::Json
            } else {
                OutputFormat::Human
            },
            cross_repo,
            extract_mode,
            verify_mode,
            extract_to: raw.extract_to,
            min_jaccard: raw.min_jaccard,
            min_containment: raw.min_containment,
            max_matches: raw.max_matches,
            min_tokens: raw.min_tokens,
            include_tests: raw.include_tests,
            excludes: raw.exclude,
            jobs: raw.jobs.map(usize::from),
            emit_mneme: raw.emit_mneme,
            base_rev: raw.base_rev,
            scope: raw.scope,
            idempotency_key: raw.idempotency_key,
        }
    }
}

/// Parse process arguments, exiting with `clap`'s usage error (code 2) on failure.
pub fn parse_env() -> CliArgs {
    RawArgs::parse().into()
}

/// Parse an explicit argument list (excluding the binary name).
#[cfg(test)]
fn parse_args_from<I>(args: I) -> Result<CliArgs, String>
where
    I: IntoIterator<Item = String>,
{
    let argv = std::iter::once("vein".to_owned()).chain(args);
    RawArgs::try_parse_from(argv)
        .map(CliArgs::from)
        .map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> CliArgs {
        parse_args_from(args.iter().map(|s| (*s).to_owned())).expect("valid CLI args")
    }

    #[test]
    fn single_repo_defaults_to_include_same_repo() {
        let cli = parse(&["/tmp/repo-a"]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn multi_repo_defaults_to_cross_repo_only() {
        let cli = parse(&["/tmp/repo-a", "/tmp/repo-b"]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::CrossRepoOnly
        );
    }

    #[test]
    fn explicit_flags_override_auto_policy() {
        let single_cross = parse(&["--cross-repo-only", "/tmp/repo-a"]);
        assert_eq!(
            single_cross.resolved_cross_repo_policy(),
            CrossRepoPolicy::CrossRepoOnly
        );

        let multi_same = parse(&["--include-same-repo", "/tmp/repo-a", "/tmp/repo-b"]);
        assert_eq!(
            multi_same.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn last_cross_repo_flag_wins_and_repeated_flags_are_accepted() {
        let cli = parse(&[
            "--include-same-repo",
            "--cross-repo-only",
            "--json",
            "--json",
            "/tmp/repo-a",
        ]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::CrossRepoOnly
        );
        assert_eq!(cli.format, OutputFormat::Json);

        let cli = parse(&[
            "--cross-repo-only",
            "--include-same-repo",
            "/tmp/a",
            "/tmp/b",
        ]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn extract_and_fix_flags_default_to_dry_run_and_support_apply_verify() {
        let dry = parse(&["--extract", "/tmp/repo-a"]);
        assert_eq!(dry.extract_mode, ExtractMode::DryRun);
        assert_eq!(dry.verify_mode, VerifyMode::Off);

        let fix_alias = parse(&["--fix", "/tmp/repo-a"]);
        assert_eq!(fix_alias.extract_mode, ExtractMode::DryRun);

        let applied = parse(&[
            "--extract",
            "--apply",
            "--verify",
            "--extract-to",
            "src/vein_shared.rs",
            "/tmp/repo-a",
        ]);
        assert_eq!(applied.extract_mode, ExtractMode::Apply);
        assert_eq!(applied.verify_mode, VerifyMode::CargoCheck);
        assert_eq!(applied.extract_to.as_deref(), Some("src/vein_shared.rs"));

        let custom = parse(&["--apply", "--verify-cmd", "cargo test", "/tmp/repo-a"]);
        assert_eq!(custom.extract_mode, ExtractMode::Apply);
        assert_eq!(
            custom.verify_mode,
            VerifyMode::CustomCommand("cargo test".to_owned())
        );

        // `--verify-cmd` wins over `--verify` regardless of order.
        let both = parse(&["--verify-cmd", "true", "--verify", "/tmp/repo-a"]);
        assert_eq!(
            both.verify_mode,
            VerifyMode::CustomCommand("true".to_owned())
        );

        let extract_to_only = parse(&["--extract-to", "src/x.rs", "/tmp/repo-a"]);
        assert_eq!(extract_to_only.extract_mode, ExtractMode::DryRun);
    }

    #[test]
    fn numeric_and_mneme_flags_parse_with_defaults() {
        let defaults = parse(&["/tmp/repo-a"]);
        assert!((defaults.min_jaccard - 0.30).abs() < 1e-12);
        assert!((defaults.min_containment - 0.55).abs() < 1e-12);
        assert_eq!(defaults.max_matches, 40);
        assert_eq!(defaults.scope, "project:onix-engineering");
        assert_eq!(defaults.idempotency_key, "vein-scan-1");
        assert_eq!(defaults.base_rev, "");

        let cli = parse(&[
            "--min-jaccard",
            "0.4",
            "--min-containment",
            "0.6",
            "--max-matches",
            "7",
            "--emit-mneme",
            "out.json",
            "--base-rev",
            "abc123",
            "--scope",
            "team:x",
            "--idempotency-key",
            "k1",
            "/tmp/repo-a",
        ]);
        assert!((cli.min_jaccard - 0.4).abs() < 1e-12);
        assert!((cli.min_containment - 0.6).abs() < 1e-12);
        assert_eq!(cli.max_matches, 7);
        assert_eq!(cli.emit_mneme, Some(PathBuf::from("out.json")));
        assert_eq!(cli.base_rev, "abc123");
        assert_eq!(cli.scope, "team:x");
        assert_eq!(cli.idempotency_key, "k1");
    }

    #[test]
    fn new_walk_and_tuning_flags_parse() {
        let cli = parse(&[
            "--include-tests",
            "--exclude",
            "generated/**",
            "--exclude",
            "legacy",
            "--min-tokens",
            "30",
            "--jobs",
            "4",
            "/tmp/repo-a",
        ]);
        assert!(cli.include_tests);
        assert_eq!(
            cli.excludes,
            vec!["generated/**".to_owned(), "legacy".to_owned()]
        );
        assert_eq!(cli.min_tokens, Some(30));
        assert_eq!(cli.jobs, Some(4));
    }

    #[test]
    fn invalid_invocations_are_rejected() {
        assert!(parse_args_from(Vec::<String>::new()).is_err());
        assert!(parse_args_from(["--bogus".to_owned(), "/tmp/a".to_owned()]).is_err());
        assert!(
            parse_args_from([
                "--max-matches".to_owned(),
                "x".to_owned(),
                "/tmp/a".to_owned()
            ])
            .is_err()
        );
        assert!(
            parse_args_from(["--jobs".to_owned(), "0".to_owned(), "/tmp/a".to_owned()]).is_err()
        );
    }
}
