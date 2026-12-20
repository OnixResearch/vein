//! Wave 41: Real-binary E2E tests for `vein --emit-mneme-miner` with `mneme miner run`,
//! `mneme watch poll`, and `mneme datalog coverage`.
//!
//! Verifies:
//! 1. `vein --emit-mneme-miner` emits a strict `mneme.miner-proposal.v1` document accepted
//!    byte-for-byte by the real `/home/brittonr/.local/bin/mneme miner run` binary.
//! 2. Running `mneme miner run` TWICE over overlapping repos (`{repo-a, repo-b}` then
//!    `{repo-b, repo-c}`) into the SAME vault commits cleanly without `invalid-predecessor`
//!    collisions, and replaying unchanged inputs is idempotent (`committed == false`).
//! 3. Epistemic `--build-fleet-index --emit-mneme-miner` also commits cleanly into the same
//!    vault via `mneme miner run`.
//! 4. `mneme watch poll` and `mneme datalog coverage` succeed cleanly on the committed vault.
//! 5. `--emit-mneme-miner` fails closed on unsupported modes (e.g. `--audit-arch`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "vein-wave41-miner-{label}-{}-{id}",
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

fn mneme_bin() -> PathBuf {
    let candidate = PathBuf::from("/home/brittonr/.local/bin/mneme");
    if candidate.is_file() {
        candidate
    } else {
        PathBuf::from("mneme")
    }
}

fn run_cmd(bin: &Path, args: &[&str]) -> Output {
    Command::new(bin)
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("failed to execute {}: {e}", bin.display()))
}

fn assert_ok(out: &Output, label: &str) {
    assert!(
        out.status.success(),
        "{label} failed (exit={:?}):\nstdout={}\nstderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn create_repo(root: &Path, name: &str, fn_name: &str) -> PathBuf {
    let repo = root.join(name);
    fs::create_dir_all(repo.join("src")).expect("create src");
    fs::write(
        repo.join("Cargo.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    )
    .expect("write Cargo.toml");
    let body = format!(
        r#"pub fn {fn_name}(raw: &str) -> String {{
    let mut out = String::with_capacity(raw.len());
    for ch in raw.trim().chars() {{
        if ch.is_ascii_alphanumeric() {{
            out.push(ch.to_ascii_lowercase());
        }} else if ch == '-' || ch == '_' || ch == ' ' {{
            if !out.ends_with('-') {{
                out.push('-');
            }}
        }}
    }}
    out.trim_matches('-').to_owned()
}}
"#
    );
    fs::write(repo.join("src/lib.rs"), body).expect("write src/lib.rs");
    repo
}

#[cfg(unix)]
fn write_vein_miner_wrapper(dir: &Path) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;

    let script_path = dir.join("vein-miner.sh");
    let out_tmp = dir.join("proposal.json");
    let script = format!(
        r#"#!/bin/sh
set -eu
req=$(cat)
base=$(printf '%s' "$req" | sed -n 's/.*"baseRevision":"\([^"]*\)".*/\1/p')
scope=$(printf '%s' "$req" | sed -n 's/.*"scope":"\([^"]*\)".*/\1/p')
since=$(printf '%s' "$req" | sed -n 's/.*"sinceCursor":"\([^"]*\)".*/\1/p')
out="{out}"
"{vein}" --no-cache --base-rev "$base" --scope "$scope" --emit-mneme-miner "$out" "$@" >/dev/null
new_cursor=$(sed -n 's/.*"newCursor": *"\([^"]*\)".*/\1/p' "$out" | head -n 1)
if [ -n "$since" ] && [ "$since" = "$new_cursor" ]; then
  printf '{{"format":"mneme.miner-proposal","version":1,"minerId":"vein","minerVersion":"0.1.0","baseRevision":"%s","newCursor":"%s","records":[],"sourceBlobs":[],"diagnostics":[]}}\n' "$base" "$new_cursor"
else
  cat "$out"
fi
"#,
        out = out_tmp.display(),
        vein = vein_bin(),
    );
    fs::write(&script_path, script).expect("write miner wrapper");
    let mut perms = fs::metadata(&script_path)
        .expect("stat wrapper")
        .permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&script_path, perms).expect("chmod wrapper");
    script_path
}

#[test]
fn emit_mneme_miner_fails_closed_on_unsupported_modes() {
    let tmp = TempDir::new("fail-closed");
    let repo = create_repo(tmp.path(), "repo-a", "normalize_slug");
    let out_path = tmp.path().join("proposal.json");

    for unsupported_flag in ["--audit-arch", "--check-schema-drift"] {
        let out = run_cmd(
            Path::new(vein_bin()),
            &[
                unsupported_flag,
                "--emit-mneme-miner",
                out_path.to_str().expect("utf8"),
                repo.to_str().expect("utf8"),
            ],
        );
        assert!(
            !out.status.success(),
            "expected {unsupported_flag} + --emit-mneme-miner to fail closed"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("--emit-mneme-miner is not supported with"),
            "unexpected stderr for {unsupported_flag}: {stderr}"
        );
        assert!(
            !out_path.exists(),
            "proposal file must not be written when mode is rejected"
        );
    }
}

#[cfg(unix)]
#[test]
fn real_mneme_miner_run_overlapping_repos_idempotent_and_watch_datalog() {
    let mneme = mneme_bin();
    assert!(
        mneme.is_file() || Command::new(&mneme).arg("--version").output().is_ok(),
        "real mneme binary not found at {}",
        mneme.display()
    );

    let tmp = TempDir::new("real-e2e");
    let vault = tmp.path().join("vault");
    let vault_str = vault.to_str().expect("utf8");
    let scope = "project:w41-fleet";

    let init = run_cmd(&mneme, &["workspace", "init", vault_str]);
    assert_ok(&init, "mneme workspace init");

    let repo_a = create_repo(tmp.path(), "repo-a", "normalize_slug_a");
    let repo_b = create_repo(tmp.path(), "repo-b", "normalize_slug_b");
    let repo_c = create_repo(tmp.path(), "repo-c", "normalize_slug_c");
    let wrapper = write_vein_miner_wrapper(tmp.path());
    let wrapper_str = wrapper.to_str().expect("utf8");

    // Run 1: mine overlapping set {repo-a, repo-b} into vault.
    let run1 = run_cmd(
        &mneme,
        &[
            "miner",
            "run",
            vault_str,
            "--scope",
            scope,
            "--exec",
            wrapper_str,
            "--",
            repo_a.to_str().expect("utf8"),
            repo_b.to_str().expect("utf8"),
        ],
    );
    assert_ok(&run1, "mneme miner run #1 (repo-a + repo-b)");
    let r1: Value = serde_json::from_slice(&run1.stdout).expect("parse run1 json");
    assert_eq!(r1["committed"], true, "run1 must commit: {r1}");
    assert_eq!(r1["sequence"], 1, "run1 sequence: {r1}");
    assert!(
        r1["recordCount"].as_u64().unwrap_or(0) >= 3,
        "expected >= 3 records in run1: {r1}"
    );
    let rev1 = r1["committedRevision"]
        .as_str()
        .expect("run1 committedRevision")
        .to_owned();

    // Run 2: mine overlapping set {repo-b, repo-c} into the SAME vault.
    // Must succeed cleanly with ZERO `invalid-predecessor` collisions on shared `repo-b`!
    let run2 = run_cmd(
        &mneme,
        &[
            "miner",
            "run",
            vault_str,
            "--scope",
            scope,
            "--exec",
            wrapper_str,
            "--",
            repo_b.to_str().expect("utf8"),
            repo_c.to_str().expect("utf8"),
        ],
    );
    assert_ok(&run2, "mneme miner run #2 (overlapping repo-b + repo-c)");
    let r2: Value = serde_json::from_slice(&run2.stdout).expect("parse run2 json");
    assert_eq!(r2["committed"], true, "run2 must commit: {r2}");
    assert_eq!(r2["sequence"], 2, "run2 sequence: {r2}");
    assert_eq!(r2["baseRevision"], rev1);
    assert!(
        r2["recordCount"].as_u64().unwrap_or(0) >= 3,
        "expected >= 3 records in run2: {r2}"
    );
    let rev2 = r2["committedRevision"]
        .as_str()
        .expect("run2 committedRevision")
        .to_owned();
    assert_ne!(rev1, rev2);

    // Run 3: replay identical {repo-b, repo-c} -> idempotent no-op via `sinceCursor == newCursor`.
    let run3 = run_cmd(
        &mneme,
        &[
            "miner",
            "run",
            vault_str,
            "--scope",
            scope,
            "--exec",
            wrapper_str,
            "--",
            repo_b.to_str().expect("utf8"),
            repo_c.to_str().expect("utf8"),
        ],
    );
    assert_ok(&run3, "mneme miner run #3 (idempotent replay)");
    let r3: Value = serde_json::from_slice(&run3.stdout).expect("parse run3 json");
    assert_eq!(
        r3["committed"], false,
        "idempotent replay must not commit: {r3}"
    );
    assert_eq!(r3["committedRevision"], rev2);

    // Run 4: epistemic `--build-fleet-index --emit-mneme-miner` into the SAME vault.
    let fleet_idx_path = tmp.path().join("fleet-index.json");
    let run4 = run_cmd(
        &mneme,
        &[
            "miner",
            "run",
            vault_str,
            "--scope",
            scope,
            "--exec",
            wrapper_str,
            "--",
            "--build-fleet-index",
            fleet_idx_path.to_str().expect("utf8"),
            repo_a.to_str().expect("utf8"),
            repo_b.to_str().expect("utf8"),
        ],
    );
    assert_ok(&run4, "mneme miner run #4 (epistemic --build-fleet-index)");
    let r4: Value = serde_json::from_slice(&run4.stdout).expect("parse run4 json");
    assert_eq!(r4["committed"], true, "run4 epistemic must commit: {r4}");
    assert_eq!(r4["sequence"], 3, "run4 sequence: {r4}");
    assert!(
        r4["recordCount"].as_u64().unwrap_or(0) >= 2,
        "expected canonical_primitive + observation records in run4: {r4}"
    );

    // Verify `mneme watch poll` works cleanly on the committed vault.
    let watch = run_cmd(
        &mneme,
        &[
            "watch",
            "poll",
            "--workspace",
            vault_str,
            "--scope",
            scope,
            "--kind",
            "entity-touch",
            "--json",
        ],
    );
    assert_ok(&watch, "mneme watch poll");
    let watch_json: Value = serde_json::from_slice(&watch.stdout).expect("parse watch json");
    assert!(
        watch_json.is_object(),
        "expected JSON object from watch poll"
    );

    // Verify `mneme datalog coverage` works cleanly on the committed vault.
    let cov = run_cmd(
        &mneme,
        &["datalog", "coverage", "--scope", scope, "--json", vault_str],
    );
    assert_ok(&cov, "mneme datalog coverage");
    let cov_json: Value = serde_json::from_slice(&cov.stdout).expect("parse datalog coverage json");
    assert!(
        cov_json.is_object(),
        "expected JSON object from datalog coverage"
    );
}
