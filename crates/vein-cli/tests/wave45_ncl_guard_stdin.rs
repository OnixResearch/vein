//! Wave 45 Pillar #1 E2E tests:
//! 1. `vein guard` on a `.ncl` file with `^[0-9a-fA-F]{64}$` catches `weaker-drift` with
//!    witness `"A".repeat(64)` + 1-line `suggested_repair` in `<30ms`, and `vein guard --fix`
//!    self-heals it so re-run exits 0.
//! 2. `vein guard` on a `.ncl` file also catches sibling-file weaker drift (`StableId`) and
//!    self-heals cleanly via `--fix`.
//! 3. `vein guard --stdin <nonexistent-path.rs>` and `vein guard --stdin <nonexistent-path.ncl>`
//!    catch weaker drift from stdin without touching disk, and reject `--stdin --fix` fail-closed.
//! 4. `lattice import --check workflows/shift-left-refresh.ncl` passes with MIR-manifest chaining.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::fleet_index::{FleetLeafIndex, LeafCrateInput};
use vein_core::index::AnalysisConfig;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("vein-wave45-{label}-{}-{id}", std::process::id()));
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
        .env_remove("VEIN_FLEET_INDEX")
        .args(args)
        .output()
        .expect("execute vein binary")
}

fn run_vein_with_stdin(args: &[&str], stdin_src: &str) -> Output {
    let mut child = Command::new(vein_bin())
        .env_remove("VEIN_FLEET_INDEX")
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn vein binary");
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(stdin_src.as_bytes())
            .expect("write stdin source");
    }
    child.wait_with_output().expect("wait for vein binary")
}

fn build_content_identity_fleet_index(dir: &Path) -> PathBuf {
    let input = LeafCrateInput {
        crate_name: "content_identity_core".to_owned(),
        package_name: "content-identity-core".to_owned(),
        repo: "content-identity-core".to_owned(),
        files: vec![(
            "src/lib.rs".to_owned(),
            r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#
            .to_owned(),
        )],
    };
    let index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());
    let json = serde_json::to_vec_pretty(&index).expect("serialize fleet index");
    let index_path = dir.join("fleet-index.json");
    fs::write(&index_path, json).expect("write fleet index");
    index_path
}

#[test]
fn guard_ncl_single_file_catches_uppercase_hex_drift_and_self_heals_with_fix() {
    let tmp = TempDir::new("ncl-single-fix");
    let repo = tmp.path().join("single-ncl-repo");
    fs::create_dir_all(&repo).expect("create repo dir");
    let ncl_path = repo.join("digest.ncl");
    fs::write(
        &ncl_path,
        "{\n  Blake3Hex = std.contract.from_predicate (std.string.is_match \"^[0-9a-fA-F]{64}$\"),\n}\n",
    )
    .expect("write digest.ncl");

    let ncl_s = ncl_path.to_str().expect("utf8 path");
    let repo_s = repo.to_str().expect("utf8 path");

    // 1. Detect weaker drift against built-in canonical lowercase baseline in <30ms.
    let check = run_vein(&[
        "guard",
        ncl_s,
        "--repo",
        repo_s,
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        !check.status.success(),
        "expected non-zero exit for weaker .ncl drift; stdout={} stderr={}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&check.stdout).expect("parse guard JSON");
    assert_eq!(report["weaker_drift_count"], 1);
    let elapsed_ms = report["elapsed_ms"].as_u64().expect("elapsed_ms u64");
    assert!(
        elapsed_ms < 30,
        "expected <30ms .ncl guard check, got {elapsed_ms}ms"
    );

    let findings = report["findings"].as_array().expect("findings array");
    assert_eq!(findings.len(), 1);
    let f = &findings[0];
    assert_eq!(f["kind"], "weaker-drift");
    assert_eq!(f["symbol"], "Blake3Hex");
    assert_eq!(f["line"], 2);
    assert_eq!(f["full_input_witness"], "A".repeat(64));
    assert_eq!(f["repair_kind"], "tighten-nickel-regex");
    assert_eq!(f["suggested_repair"]["replacement"], "\"^[0-9a-f]{64}$\"");

    // 2. Self-heal with `--fix`.
    let fix = run_vein(&[
        "guard",
        ncl_s,
        "--repo",
        repo_s,
        "--fix",
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        fix.status.success(),
        "expected --fix to self-heal .ncl drift and exit 0; stdout={} stderr={}",
        String::from_utf8_lossy(&fix.stdout),
        String::from_utf8_lossy(&fix.stderr)
    );
    let fix_report: serde_json::Value =
        serde_json::from_slice(&fix.stdout).expect("parse --fix JSON");
    assert_eq!(fix_report["applied_fixes"], 1);

    let repaired = fs::read_to_string(&ncl_path).expect("read repaired digest.ncl");
    assert!(
        repaired.contains("\"^[0-9a-f]{64}$\""),
        "expected repaired lowercase regex, got:\n{repaired}"
    );
    assert!(!repaired.contains("A-F"));

    // 3. Re-running `vein guard` after `--fix` exits 0 with 0 findings.
    let recheck = run_vein(&[
        "guard",
        ncl_s,
        "--repo",
        repo_s,
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        recheck.status.success(),
        "expected clean recheck after --fix; stdout={} stderr={}",
        String::from_utf8_lossy(&recheck.stdout),
        String::from_utf8_lossy(&recheck.stderr)
    );
    let recheck_report: serde_json::Value =
        serde_json::from_slice(&recheck.stdout).expect("parse recheck JSON");
    assert_eq!(recheck_report["weaker_drift_count"], 0);
}

#[test]
fn guard_ncl_sibling_file_drift_catches_and_fixes_stable_id() {
    let tmp = TempDir::new("ncl-sibling-fix");
    let repo = tmp.path().join("ncl-sibling-repo");
    fs::create_dir_all(&repo).expect("create repo dir");
    fs::write(
        repo.join("canonical.ncl"),
        "{\n  StableId = std.contract.from_predicate (std.string.is_match \"^[a-z][a-z0-9_-]{1,63}$\"),\n}\n",
    )
    .expect("write canonical.ncl");
    let edited = repo.join("consumer.ncl");
    fs::write(
        &edited,
        "{\n  StableId = std.contract.from_predicate (std.string.is_match \"^[a-z0-9_-]+$\"),\n}\n",
    )
    .expect("write consumer.ncl");

    let edited_s = edited.to_str().expect("utf8 path");
    let repo_s = repo.to_str().expect("utf8 path");

    let out = run_vein(&[
        "guard",
        edited_s,
        "--repo",
        repo_s,
        "--fix",
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        out.status.success(),
        "expected sibling .ncl --fix to succeed; stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse JSON");
    assert_eq!(report["weaker_drift_count"], 1);
    assert_eq!(report["applied_fixes"], 1);
    assert_eq!(report["findings"][0]["full_input_witness"], "0");
    assert_eq!(
        report["findings"][0]["suggested_repair"]["replacement"],
        "\"^[a-z][a-z0-9_-]{1,63}$\""
    );

    let after = fs::read_to_string(&edited).expect("read repaired consumer.ncl");
    assert!(after.contains("\"^[a-z][a-z0-9_-]{1,63}$\""));
}

#[test]
fn guard_stdin_checks_nonexistent_rs_and_ncl_without_touching_disk_and_rejects_fix() {
    let tmp = TempDir::new("stdin-guard");
    let index_path = build_content_identity_fleet_index(tmp.path());
    let index_s = index_path.to_str().expect("utf8 path");

    // 1. Nonexistent `.rs` path guarded via `--stdin` against FleetLeafIndex.
    let virtual_rs = tmp.path().join("uncreated/src/proposed_digest.rs");
    assert!(!virtual_rs.exists());
    let virtual_rs_s = virtual_rs.to_str().expect("utf8 path");
    let weaker_rs = r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}
"#;
    let rs_out = run_vein_with_stdin(
        &[
            "guard",
            "--stdin",
            virtual_rs_s,
            "--fleet-index",
            index_s,
            "--fail-on-weaker-drift",
            "--json",
        ],
        weaker_rs,
    );
    assert!(
        !rs_out.status.success(),
        "expected non-zero exit for weaker .rs stdin drift; stdout={} stderr={}",
        String::from_utf8_lossy(&rs_out.stdout),
        String::from_utf8_lossy(&rs_out.stderr)
    );
    assert!(
        !virtual_rs.exists(),
        "--stdin must never create file on disk"
    );
    let rs_report: serde_json::Value =
        serde_json::from_slice(&rs_out.stdout).expect("parse .rs stdin JSON");
    assert_eq!(rs_report["weaker_drift_count"], 1);
    let rs_drift = rs_report["findings"]
        .as_array()
        .expect("findings array")
        .iter()
        .find(|f| f["kind"] == "weaker-drift")
        .expect("weaker-drift finding");
    assert_eq!(rs_drift["full_input_witness"], "A".repeat(64));

    // 2. Nonexistent `.ncl` path guarded via `--stdin` against built-in canonical baseline.
    let virtual_ncl = tmp.path().join("uncreated/contracts/proposed_hash.ncl");
    assert!(!virtual_ncl.exists());
    let virtual_ncl_s = virtual_ncl.to_str().expect("utf8 path");
    let weaker_ncl = "{\n  Blake3HexContract = std.contract.from_predicate (std.string.is_match \"^[0-9a-fA-F]{64}$\"),\n}\n";
    let ncl_out = run_vein_with_stdin(
        &[
            "guard",
            "--stdin",
            virtual_ncl_s,
            "--fail-on-weaker-drift",
            "--json",
        ],
        weaker_ncl,
    );
    assert!(
        !ncl_out.status.success(),
        "expected non-zero exit for weaker .ncl stdin drift; stdout={} stderr={}",
        String::from_utf8_lossy(&ncl_out.stdout),
        String::from_utf8_lossy(&ncl_out.stderr)
    );
    assert!(
        !virtual_ncl.exists(),
        "--stdin must never create file on disk"
    );
    let ncl_report: serde_json::Value =
        serde_json::from_slice(&ncl_out.stdout).expect("parse .ncl stdin JSON");
    assert_eq!(ncl_report["weaker_drift_count"], 1);
    assert_eq!(ncl_report["findings"][0]["kind"], "weaker-drift");
    assert_eq!(ncl_report["findings"][0]["symbol"], "Blake3HexContract");
    assert_eq!(
        ncl_report["findings"][0]["full_input_witness"],
        "A".repeat(64)
    );
    assert_eq!(
        ncl_report["findings"][0]["suggested_repair"]["replacement"],
        "\"^[0-9a-f]{64}$\""
    );

    // 3. `--stdin` combined with `--fix` must fail closed.
    let rejected = run_vein_with_stdin(
        &["guard", "--stdin", "--fix", virtual_ncl_s, "--json"],
        weaker_ncl,
    );
    assert!(
        !rejected.status.success(),
        "expected --stdin --fix to fail closed"
    );
    let err = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        err.contains("--stdin") && err.contains("--fix"),
        "expected descriptive --stdin/--fix error, got: {err}"
    );
    assert!(!virtual_ncl.exists());

    // 4. Default on-disk mode (without `--stdin`) still fails closed for missing files.
    let missing = run_vein(&["guard", virtual_ncl_s, "--json"]);
    assert!(
        !missing.status.success(),
        "expected on-disk guard to fail closed on missing file"
    );
}

#[test]
fn shift_left_refresh_workflow_chains_mir_manifests_and_passes_lattice_check() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let workflow = manifest_dir
        .join("../..")
        .join("workflows/shift-left-refresh.ncl");
    assert!(workflow.is_file(), "missing {}", workflow.display());

    let src = fs::read_to_string(&workflow).expect("read shift-left-refresh.ncl");
    assert!(src.contains("refresh-mir-manifests"));
    assert!(src.contains("--emit-mir-manifest"));
    assert!(src.contains("--mir-manifest"));

    let Some(lattice_bin) = find_lattice_binary() else {
        return;
    };

    let out = Command::new(&lattice_bin)
        .args(["import", "--check"])
        .arg(&workflow)
        .output()
        .expect("run lattice import --check");
    assert!(
        out.status.success(),
        "lattice import --check failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("shift-left-refresh")
            && (stdout.contains("Checked 'shift-left-refresh'") || stdout.contains("valid: true")),
        "unexpected lattice output: {stdout}"
    );
}

fn find_lattice_binary() -> Option<PathBuf> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("lattice");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let candidate = PathBuf::from(home).join(".local/bin/lattice");
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}
