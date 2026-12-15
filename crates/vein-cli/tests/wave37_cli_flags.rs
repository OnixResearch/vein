//! Wave 37: End-to-end CLI mode/flag exhaustiveness and fail-closed validation tests.
//!
//! Verifies that:
//! - Mutually exclusive specialized execution modes fail closed with non-zero exit and
//!   clear diagnostics instead of one mode silently shadowing another.
//! - Mode-sensitive flags (`--diff-base`, `--apply`, `--baseline`, `--save-baseline`,
//!   `--sarif`, `--extract*`) fail closed when paired with modes that do not honor them.
//! - Supported mode/flag combinations continue to execute cleanly end-to-end.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "vein-wave37-cli-flags-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn vein_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vein")
}

fn run_vein(args: &[&str]) -> Output {
    Command::new(vein_bin())
        .args(args)
        .output()
        .expect("execute vein binary")
}

fn assert_fails_with(args: &[&str], expected_substrings: &[&str]) {
    let out = run_vein(args);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "expected non-zero exit for {args:?}, got success:\nstdout={stdout}\nstderr={stderr}"
    );
    for needle in expected_substrings {
        assert!(
            stderr.contains(needle),
            "expected stderr for {args:?} to contain {needle:?}, got:\nstderr={stderr}\nstdout={stdout}"
        );
    }
}

fn create_minimal_rust_repo(root: &Path) -> PathBuf {
    let repo = root.join("sample-repo");
    fs::create_dir_all(repo.join("src")).expect("create src dir");
    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"sample-repo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write Cargo.toml");
    fs::write(
        repo.join("src/lib.rs"),
        "pub fn add_one(x: u32) -> u32 {\n    x.wrapping_add(1)\n}\n",
    )
    .expect("write src/lib.rs");
    repo
}

#[test]
fn mutually_exclusive_modes_exit_nonzero_with_diagnostic() {
    let tmp = TempDir::new("mutex");
    let repo = create_minimal_rust_repo(tmp.path());
    let repo_s = repo.to_str().expect("utf8 path");
    let dumper_s = tmp.path().join("Dump.lean");
    let dumper_s = dumper_s.to_str().expect("utf8 path");
    let edits_s = tmp.path().join("edits.json");
    let edits_s = edits_s.to_str().expect("utf8 path");
    let idx_s = tmp.path().join("idx.json");
    let idx_s = idx_s.to_str().expect("utf8 path");
    let idx2_s = tmp.path().join("idx2.json");
    let idx2_s = idx2_s.to_str().expect("utf8 path");

    assert_fails_with(
        &["--fix-all-drift", "--consolidate-algo-equiv", repo_s],
        &[
            "mutually exclusive",
            "--fix-all-drift",
            "--consolidate-algo-equiv",
        ],
    );
    assert_fails_with(
        &["--find-semantic-drift", "--find-algo-equiv", repo_s],
        &[
            "mutually exclusive",
            "--find-algo-equiv",
            "--find-semantic-drift",
        ],
    );
    assert_fails_with(
        &["--audit-arch", "--check-schema-drift", repo_s],
        &["mutually exclusive", "--check-schema-drift", "--audit-arch"],
    );
    assert_fails_with(
        &[
            "--build-fleet-index",
            idx_s,
            "--fleet-index",
            idx2_s,
            repo_s,
        ],
        &["--build-fleet-index"],
    );
    assert_fails_with(
        &["--emit-lean-dumper", dumper_s, "--audit-arch", repo_s],
        &["mutually exclusive", "--emit-lean-dumper", "--audit-arch"],
    );
    assert_fails_with(
        &[
            "--apply-edits",
            edits_s,
            "--check-rust-nickel-drift",
            repo_s,
        ],
        &[
            "mutually exclusive",
            "--apply-edits",
            "--check-rust-nickel-drift",
        ],
    );
    assert_fails_with(
        &["--extract", "--audit-arch", repo_s],
        &["--extract", "--audit-arch"],
    );
}

#[test]
fn unsupported_diff_base_modes_exit_nonzero() {
    let tmp = TempDir::new("diff-base");
    let repo = create_minimal_rust_repo(tmp.path());
    let repo_s = repo.to_str().expect("utf8 path");
    let idx_s = tmp.path().join("idx.json");
    let idx_s = idx_s.to_str().expect("utf8 path");
    let out_s = tmp.path().join("out");
    let out_s = out_s.to_str().expect("utf8 path");
    let dumper_s = tmp.path().join("Dump.lean");
    let dumper_s = dumper_s.to_str().expect("utf8 path");
    let edits_s = tmp.path().join("edits.json");
    let edits_s = edits_s.to_str().expect("utf8 path");

    for (args, expected_mode) in [
        (
            vec!["--audit-arch", "--diff-base", "HEAD", repo_s],
            "--audit-arch",
        ),
        (
            vec!["--check-schema-drift", "--diff-base", "HEAD", repo_s],
            "--check-schema-drift",
        ),
        (
            vec!["--build-fleet-index", idx_s, "--diff-base", "HEAD", repo_s],
            "--build-fleet-index",
        ),
        (
            vec!["--fleet-index", idx_s, "--diff-base", "HEAD", repo_s],
            "--fleet-index",
        ),
        (
            vec!["--apply-edits", edits_s, "--diff-base", "HEAD"],
            "--apply-edits",
        ),
        (
            vec![
                "--emit-nickel-contracts",
                out_s,
                "--diff-base",
                "HEAD",
                repo_s,
            ],
            "--emit-nickel-contracts",
        ),
        (
            vec!["--emit-lean-dumper", dumper_s, "--diff-base", "HEAD"],
            "--emit-lean-dumper",
        ),
    ] {
        assert_fails_with(&args, &["--diff-base is not supported with", expected_mode]);
    }
}

#[test]
fn unsupported_apply_modes_exit_nonzero() {
    let tmp = TempDir::new("apply");
    let repo = create_minimal_rust_repo(tmp.path());
    let repo_s = repo.to_str().expect("utf8 path");
    let idx_s = tmp.path().join("idx.json");
    let idx_s = idx_s.to_str().expect("utf8 path");
    let out_s = tmp.path().join("out");
    let out_s = out_s.to_str().expect("utf8 path");
    let dumper_s = tmp.path().join("Dump.lean");
    let dumper_s = dumper_s.to_str().expect("utf8 path");
    let edits_s = tmp.path().join("edits.json");
    let edits_s = edits_s.to_str().expect("utf8 path");

    assert_fails_with(
        &["--find-semantic-drift", "--apply", repo_s],
        &["--apply", "--fix-semantic-drift"],
    );
    assert_fails_with(
        &["--check-rust-nickel-drift", "--apply", repo_s],
        &["--apply", "--fix-rust-nickel-drift"],
    );

    for (args, expected_mode) in [
        (vec!["--audit-arch", "--apply", repo_s], "--audit-arch"),
        (
            vec!["--check-schema-drift", "--apply", repo_s],
            "--check-schema-drift",
        ),
        (
            vec!["--find-algo-equiv", "--apply", repo_s],
            "--find-algo-equiv",
        ),
        (
            vec!["--build-fleet-index", idx_s, "--apply", repo_s],
            "--build-fleet-index",
        ),
        (
            vec!["--fleet-index", idx_s, "--apply", repo_s],
            "--fleet-index",
        ),
        (vec!["--apply-edits", edits_s, "--apply"], "--apply-edits"),
        (
            vec!["--emit-nickel-contracts", out_s, "--apply", repo_s],
            "--emit-nickel-contracts",
        ),
        (
            vec!["--emit-lean-dumper", dumper_s, "--apply"],
            "--emit-lean-dumper",
        ),
    ] {
        assert_fails_with(&args, &["--apply is not supported with", expected_mode]);
    }
}

#[test]
fn unsupported_baseline_and_sarif_modes_exit_nonzero() {
    let tmp = TempDir::new("baseline-sarif");
    let repo = create_minimal_rust_repo(tmp.path());
    let repo_s = repo.to_str().expect("utf8 path");
    let base_s = tmp.path().join("base.json");
    let base_s = base_s.to_str().expect("utf8 path");
    let dumper_s = tmp.path().join("Dump.lean");
    let dumper_s = dumper_s.to_str().expect("utf8 path");

    for flag in ["--baseline", "--save-baseline"] {
        assert_fails_with(
            &["--audit-arch", flag, base_s, repo_s],
            &[flag, "default scan mode", "--audit-arch"],
        );
        assert_fails_with(
            &["--find-semantic-drift", flag, base_s, repo_s],
            &[flag, "default scan mode", "--find-semantic-drift"],
        );
        assert_fails_with(
            &["--consolidate-algo-equiv", flag, base_s, repo_s],
            &[flag, "default scan mode", "--consolidate-algo-equiv"],
        );
        assert_fails_with(
            &["--emit-lean-dumper", dumper_s, flag, base_s],
            &[flag, "default scan mode", "--emit-lean-dumper"],
        );
    }

    assert_fails_with(
        &["--sarif", "--extract", repo_s],
        &["--sarif cannot be combined with", "--extract/--apply"],
    );
    assert_fails_with(
        &["--sarif", "--emit-lean-dumper", dumper_s],
        &["--sarif cannot be combined with", "--emit-lean-dumper"],
    );
    assert_fails_with(
        &["--sarif", "--audit-arch", repo_s],
        &["--sarif cannot be combined with", "--audit-arch"],
    );
    assert_fails_with(
        &["--sarif", "--check-schema-drift", repo_s],
        &["--sarif cannot be combined with", "--check-schema-drift"],
    );
    assert_fails_with(
        &["--sarif", "--fix-all-drift", repo_s],
        &["--sarif cannot be combined with", "--fix-all-drift"],
    );
    assert_fails_with(
        &["--sarif", "--consolidate-algo-equiv", repo_s],
        &[
            "--sarif cannot be combined with",
            "--consolidate-algo-equiv",
        ],
    );
}

#[test]
fn supported_mode_flag_pairs_succeed_end_to_end() {
    let tmp = TempDir::new("supported");
    let repo = create_minimal_rust_repo(tmp.path());
    let repo_s = repo.to_str().expect("utf8 path");
    let base_s = tmp.path().join("baseline.json");
    let base_s = base_s.to_str().expect("utf8 path");
    let dumper_s = tmp.path().join("DumpElab.lean");
    let dumper_s = dumper_s.to_str().expect("utf8 path");

    let cases: &[&[&str]] = &[
        &["--no-cache", "--sarif", repo_s],
        &["--no-cache", "--json", "--save-baseline", base_s, repo_s],
        &["--no-cache", "--json", "--baseline", base_s, repo_s],
        &["--no-cache", "--extract", "--json", repo_s],
        &["--no-cache", "--audit-arch", "--json", repo_s],
        &["--no-cache", "--check-schema-drift", "--json", repo_s],
        &["--no-cache", "--find-algo-equiv", "--sarif", repo_s],
        &["--no-cache", "--find-semantic-drift", "--sarif", repo_s],
        &["--no-cache", "--check-rust-nickel-drift", "--sarif", repo_s],
        &["--emit-lean-dumper", dumper_s],
    ];

    for args in cases {
        let out = run_vein(args);
        assert!(
            out.status.success(),
            "expected success for {args:?}:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    assert!(Path::new(dumper_s).is_file());
}
