//! Wave 42 Pillar #3: End-to-end tests for the fast `<30ms` post-edit agent guard
//! (`vein guard <FILE>`).
//!
//! Verifies:
//! 1. Edited `.rs` file duplicating a `FleetLeafIndex` primitive triggers
//!    `duplicate-primitive` with exact `canonical_import`
//!    (`use content_identity_core::is_blake3_hex`), `crate_name`, `symbol`, `line`,
//!    and `kamacite_function_address`, and exits non-zero under `--fail-on-duplicates`.
//! 2. Edited `.rs` file weakening a canonical lowercase-hex validator
//!    (`b.is_ascii_hexdigit()`) triggers `weaker-drift` with concrete
//!    `full_input_witness` (`"A".repeat(64)`), `suggested_repair` span, and exits
//!    non-zero under `--fail-on-weaker-drift`, then passes cleanly after applying
//!    the suggested repair.
//! 3. `--mneme-decisions` suppresses rejected findings cleanly (exit 0), and a clean
//!    unrelated `.rs` file exits 0 with `findings: []`.
//! 4. Unsupported non-source extensions exit 0 cleanly, while missing files fail closed.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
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
        let path = std::env::temp_dir().join(format!(
            "vein-wave42-guard-{label}-{}-{id}",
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
        .env_remove("VEIN_FLEET_INDEX")
        .args(args)
        .output()
        .expect("execute vein binary")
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

fn create_consumer_repo(root: &Path, name: &str) -> PathBuf {
    let repo = root.join(name);
    fs::create_dir_all(repo.join("src")).expect("create src");
    fs::write(
        repo.join("Cargo.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    )
    .expect("write Cargo.toml");
    repo
}

#[test]
fn duplicate_fleet_primitive_emits_canonical_import_and_fails_when_requested() {
    let tmp = TempDir::new("dup-primitive");
    let index_path = build_content_identity_fleet_index(tmp.path());
    let repo = create_consumer_repo(tmp.path(), "downstream-service");
    let edited = repo.join("src/digest.rs");
    fs::write(
        &edited,
        r#"pub fn check_digest_hex(input: &str) -> bool {
    input.len() == 64 && input.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    )
    .expect("write edited file");

    let edited_s = edited.to_str().expect("utf8 path");
    let index_s = index_path.to_str().expect("utf8 path");
    let repo_s = repo.to_str().expect("utf8 path");

    // With --fail-on-duplicates: exits non-zero and emits structured JSON on stdout.
    let out = run_vein(&[
        "guard",
        edited_s,
        "--repo",
        repo_s,
        "--fleet-index",
        index_s,
        "--fail-on-duplicates",
        "--json",
    ]);
    assert!(
        !out.status.success(),
        "expected non-zero exit under --fail-on-duplicates:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );

    let report: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse guard JSON report");
    assert_eq!(report["schema_version"], 1);
    assert_eq!(report["mode"], "guard");
    assert_eq!(report["duplicate_count"], 1);
    assert_eq!(report["weaker_drift_count"], 0);

    let findings = report["findings"].as_array().expect("findings array");
    assert_eq!(findings.len(), 1, "expected 1 finding: {report:#}");
    let f = &findings[0];
    assert_eq!(f["kind"], "duplicate-primitive");
    assert_eq!(f["symbol"], "check_digest_hex");
    assert_eq!(f["line"], 1);
    assert_eq!(f["crate_name"], "content_identity_core");
    assert_eq!(
        f["canonical_import"],
        "use content_identity_core::is_blake3_hex"
    );
    let addr = f["kamacite_function_address"]
        .as_str()
        .expect("kamacite_function_address string");
    assert_eq!(
        addr.len(),
        64,
        "expected 64-char BLAKE3 hex address: {addr}"
    );
    assert!(
        addr.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        "expected lowercase hex address: {addr}"
    );

    // Without --fail-on-duplicates: exits 0 while still reporting the finding.
    let advisory = run_vein(&[
        "guard",
        edited_s,
        "--repo",
        repo_s,
        "--fleet-index",
        index_s,
        "--json",
    ]);
    assert!(
        advisory.status.success(),
        "expected exit 0 without --fail-on-duplicates:\nstderr={}",
        String::from_utf8_lossy(&advisory.stderr)
    );
    let advisory_report: serde_json::Value =
        serde_json::from_slice(&advisory.stdout).expect("parse advisory JSON");
    assert_eq!(advisory_report["duplicate_count"], 1);
}

#[test]
fn weaker_lowercase_hex_drift_emits_witness_repair_and_passes_after_fix() {
    let tmp = TempDir::new("weaker-drift");
    let repo = create_consumer_repo(tmp.path(), "hex-guard-repo");

    // Canonical strict lowercase-hex validator already in the repo.
    fs::write(
        repo.join("src/canonical.rs"),
        r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    )
    .expect("write canonical.rs");

    // Edited file weakens the validator by accepting uppercase ASCII hex digits.
    let edited = repo.join("src/a_edited.rs");
    let edited_source = r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}
"#;
    fs::write(&edited, edited_source).expect("write a_edited.rs");

    let edited_s = edited.to_str().expect("utf8 path");
    let repo_s = repo.to_str().expect("utf8 path");

    let out = run_vein(&[
        "guard",
        edited_s,
        "--repo",
        repo_s,
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        !out.status.success(),
        "expected non-zero exit under --fail-on-weaker-drift:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );

    let report: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse guard JSON report");
    assert_eq!(report["schema_version"], 1);
    assert_eq!(report["mode"], "guard");
    assert_eq!(report["weaker_drift_count"], 1, "{report:#}");

    let findings = report["findings"].as_array().expect("findings array");
    assert_eq!(findings.len(), 1, "{report:#}");
    let f = &findings[0];
    assert_eq!(f["kind"], "weaker-drift");
    assert_eq!(f["symbol"], "is_blake3_hex");
    assert_eq!(f["line"], 1);
    assert_eq!(f["full_input_witness"], "A".repeat(64));
    assert_eq!(f["repair_kind"], "lowercase-hex");

    let repair = f["suggested_repair"]
        .as_object()
        .expect("suggested_repair object");
    let start_byte = repair["start_byte"].as_u64().expect("start_byte") as usize;
    let end_byte = repair["end_byte"].as_u64().expect("end_byte") as usize;
    let replacement = repair["replacement"].as_str().expect("replacement");
    assert!(
        replacement.contains("is_ascii_uppercase"),
        "expected lowercase-hex tightening replacement, got: {replacement}"
    );

    // Apply the suggested repair span directly to the edited file and re-run guard.
    let mut repaired = String::new();
    repaired.push_str(&edited_source[..start_byte]);
    repaired.push_str(replacement);
    repaired.push_str(&edited_source[end_byte..]);
    fs::write(&edited, &repaired).expect("write repaired a_edited.rs");

    let after = run_vein(&[
        "guard",
        edited_s,
        "--repo",
        repo_s,
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        after.status.success(),
        "expected guard to pass cleanly after applying suggested repair:\nrepaired:\n{repaired}\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&after.stdout),
        String::from_utf8_lossy(&after.stderr),
    );
    let after_report: serde_json::Value =
        serde_json::from_slice(&after.stdout).expect("parse post-repair JSON");
    assert_eq!(after_report["weaker_drift_count"], 0, "{after_report:#}");
    assert_eq!(
        after_report["findings"]
            .as_array()
            .expect("findings array")
            .len(),
        0
    );
}

#[test]
fn mneme_decisions_suppresses_rejected_findings_and_clean_file_exits_zero() {
    let tmp = TempDir::new("mneme-suppress");
    let index_path = build_content_identity_fleet_index(tmp.path());
    let repo = create_consumer_repo(tmp.path(), "clean-service");

    // 1. Duplicated function suppressed via --mneme-decisions exits 0 cleanly.
    let dup_file = repo.join("src/dup.rs");
    fs::write(
        &dup_file,
        r#"pub fn local_blake3_copy(input: &str) -> bool {
    input.len() == 64 && input.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    )
    .expect("write dup.rs");

    let decisions_path = tmp.path().join("decisions.json");
    fs::write(
        &decisions_path,
        r#"{
  "decisions": [
    {
      "decision": "rejected",
      "symbol": "local_blake3_copy",
      "rationale": "intentional zero-dep bootstrap helper"
    }
  ]
}"#,
    )
    .expect("write decisions.json");

    let suppressed_out = run_vein(&[
        "guard",
        dup_file.to_str().expect("utf8 path"),
        "--repo",
        repo.to_str().expect("utf8 path"),
        "--fleet-index",
        index_path.to_str().expect("utf8 path"),
        "--mneme-decisions",
        decisions_path.to_str().expect("utf8 path"),
        "--fail-on-duplicates",
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        suppressed_out.status.success(),
        "expected exit 0 when finding is suppressed by --mneme-decisions:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&suppressed_out.stdout),
        String::from_utf8_lossy(&suppressed_out.stderr),
    );
    let suppressed_report: serde_json::Value =
        serde_json::from_slice(&suppressed_out.stdout).expect("parse suppressed JSON");
    assert_eq!(suppressed_report["duplicate_count"], 0);
    assert_eq!(suppressed_report["weaker_drift_count"], 0);
    assert_eq!(suppressed_report["suppressed_count"], 1);
    assert_eq!(
        suppressed_report["findings"]
            .as_array()
            .expect("findings")
            .len(),
        0
    );

    // 2. Clean unrelated .rs file exits 0 with `findings: []`.
    let clean_file = repo.join("src/unrelated.rs");
    fs::write(
        &clean_file,
        r#"pub fn compute_weighted_score(alpha: u64, beta: u64) -> u64 {
    alpha.saturating_mul(3).saturating_add(beta.saturating_mul(5))
}
"#,
    )
    .expect("write unrelated.rs");

    let clean_out = run_vein(&[
        "guard",
        clean_file.to_str().expect("utf8 path"),
        "--repo",
        repo.to_str().expect("utf8 path"),
        "--fleet-index",
        index_path.to_str().expect("utf8 path"),
        "--fail-on-duplicates",
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        clean_out.status.success(),
        "expected exit 0 for clean unrelated file:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&clean_out.stdout),
        String::from_utf8_lossy(&clean_out.stderr),
    );
    let clean_report: serde_json::Value =
        serde_json::from_slice(&clean_out.stdout).expect("parse clean JSON");
    assert_eq!(clean_report["schema_version"], 1);
    assert_eq!(clean_report["mode"], "guard");
    assert_eq!(clean_report["duplicate_count"], 0);
    assert_eq!(clean_report["weaker_drift_count"], 0);
    assert_eq!(
        clean_report["findings"].as_array().expect("findings").len(),
        0
    );
}

#[test]
fn unsupported_extension_exits_zero_and_missing_file_fails_closed() {
    let tmp = TempDir::new("edge-cases");
    let notes = tmp.path().join("README.md");
    fs::write(&notes, "# Hello\n").expect("write README.md");

    let ok_out = run_vein(&[
        "guard",
        notes.to_str().expect("utf8 path"),
        "--fail-on-duplicates",
        "--fail-on-weaker-drift",
        "--json",
    ]);
    assert!(
        ok_out.status.success(),
        "expected unsupported extension to exit 0:\nstderr={}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&ok_out.stdout).expect("parse unsupported-ext JSON");
    assert_eq!(report["findings"].as_array().expect("findings").len(), 0);

    let missing = tmp.path().join("does-not-exist.rs");
    let bad_out = run_vein(&["guard", missing.to_str().expect("utf8 path")]);
    assert!(
        !bad_out.status.success(),
        "expected missing file to fail closed"
    );
}
