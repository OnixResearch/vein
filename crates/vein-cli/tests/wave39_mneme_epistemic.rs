//! Wave 39: Full epistemic Mneme integration end-to-end CLI tests.
//!
//! Covers:
//! 1. Default scan `--emit-mneme` + `--mneme-prev-state` lifecycle v2 (`seam_cluster`,
//!    `member_of`, and `resolved` tombstones on Pass 2 after fixing a clone).
//! 2. `--build-fleet-index --emit-mneme` emitting `canonical_primitive` entities and
//!    `observation` records for `mneme-recall`.
//! 3. `--find-semantic-drift --emit-mneme` and `--fix-all-drift --emit-mneme` emitting
//!    epistemic `assertion` records with `full-input-witness` and `consolidation_outcome`.
//! 4. `--mneme-decisions` suppressing human-rejected seams and drift findings, and
//!    failing closed on unsupported modes.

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
            "vein-wave39-mneme-{label}-{}-{id}",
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

fn assert_ok(out: &Output, label: &str) {
    assert!(
        out.status.success(),
        "{label} failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn records(cmd: &Value) -> &[Value] {
    cmd["records"].as_array().map_or(&[], Vec::as_slice)
}

fn record_type(record: &Value) -> &str {
    record["fields"][1]["v"].as_str().unwrap_or_default()
}

fn payload_entry<'a>(record: &'a Value, key: &str) -> Option<&'a Value> {
    record["fields"][7]["entries"]
        .as_array()?
        .iter()
        .find(|e| e["key"]["v"] == key)
        .map(|e| &e["value"])
}

fn property<'a>(record: &'a Value, key: &str) -> Option<&'a Value> {
    payload_entry(record, "properties")?["entries"]
        .as_array()?
        .iter()
        .find(|e| e["key"]["v"] == key)
        .map(|e| &e["value"])
}

fn create_clone_repo(root: &Path) -> PathBuf {
    let repo = root.join("clone-repo");
    fs::create_dir_all(repo.join("src")).expect("create src");
    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"clone-repo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write Cargo.toml");
    let body = r#"pub fn normalize_slug_a(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.trim().chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '-' || ch == '_' || ch == ' ' {
            if !out.ends_with('-') {
                out.push('-');
            }
        }
    }
    out.trim_matches('-').to_owned()
}

pub fn normalize_slug_b(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.trim().chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '-' || ch == '_' || ch == ' ' {
            if !out.ends_with('-') {
                out.push('-');
            }
        }
    }
    out.trim_matches('-').to_owned()
}
"#;
    fs::write(repo.join("src/lib.rs"), body).expect("write src/lib.rs");
    repo
}

#[test]
fn default_scan_mneme_v2_lifecycle_emits_tombstones_on_resolution() {
    let tmp = TempDir::new("lifecycle");
    let repo = create_clone_repo(tmp.path());
    let state_path = tmp.path().join("mneme-state.json");
    let cmd1_path = tmp.path().join("cmd1.json");
    let cmd2_path = tmp.path().join("cmd2.json");

    // Pass 1: duplicate exists -> emits seam_cluster, member_of, similar_structure, and saves state.
    let out1 = run_vein(&[
        "--no-cache",
        "--emit-mneme",
        cmd1_path.to_str().unwrap(),
        "--mneme-prev-state",
        state_path.to_str().unwrap(),
        "--base-rev",
        "rev-1",
        "--idempotency-key",
        "pass-1",
        repo.to_str().unwrap(),
    ]);
    assert_ok(&out1, "pass 1 scan");

    let cmd1: Value =
        serde_json::from_str(&fs::read_to_string(&cmd1_path).expect("read cmd1")).unwrap();
    assert_eq!(cmd1["format"], "mneme.workspace-command");
    let seam_clusters: Vec<&Value> = records(&cmd1)
        .iter()
        .filter(|r| {
            record_type(r) == "entity"
                && payload_entry(r, "entity-type").is_some_and(|v| v["v"] == "seam_cluster")
        })
        .collect();
    assert!(
        !seam_clusters.is_empty(),
        "expected v2 seam_cluster entity in pass 1"
    );
    let member_of_rels: Vec<&Value> = records(&cmd1)
        .iter()
        .filter(|r| {
            record_type(r) == "relation"
                && payload_entry(r, "relation-type").is_some_and(|v| v["v"] == "member_of")
        })
        .collect();
    assert!(
        !member_of_rels.is_empty(),
        "expected v2 member_of relations in pass 1"
    );
    assert!(
        state_path.is_file(),
        "expected --mneme-prev-state file to be written atomically"
    );

    // Resolve the clone by removing `normalize_slug_b`.
    fs::write(
        repo.join("src/lib.rs"),
        r#"pub fn normalize_slug_a(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.trim().chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '-' || ch == '_' || ch == ' ' {
            if !out.ends_with('-') {
                out.push('-');
            }
        }
    }
    out.trim_matches('-').to_owned()
}
"#,
    )
    .expect("resolve clone");

    // Pass 2: clone vanished -> emits `resolved` tombstones for previous relations.
    let out2 = run_vein(&[
        "--no-cache",
        "--emit-mneme",
        cmd2_path.to_str().unwrap(),
        "--mneme-prev-state",
        state_path.to_str().unwrap(),
        "--base-rev",
        "rev-2",
        "--idempotency-key",
        "pass-2",
        repo.to_str().unwrap(),
    ]);
    assert_ok(&out2, "pass 2 scan");

    let cmd2: Value =
        serde_json::from_str(&fs::read_to_string(&cmd2_path).expect("read cmd2")).unwrap();
    let resolved: Vec<&Value> = records(&cmd2)
        .iter()
        .filter(|r| {
            record_type(r) == "relation"
                && property(r, "status").is_some_and(|v| v["v"] == "resolved")
        })
        .collect();
    assert!(
        !resolved.is_empty(),
        "expected resolved tombstones in pass 2 after fixing clone, got: {cmd2}"
    );
    assert!(
        resolved
            .iter()
            .all(|r| property(r, "resolved-at-revision").is_some_and(|v| v["v"] == "rev-2"))
    );
}

#[test]
fn build_fleet_index_emit_mneme_emits_canonical_primitives() {
    let tmp = TempDir::new("fleet-prims");
    let leaf = tmp.path().join("content-identity-core");
    fs::create_dir_all(leaf.join("src")).expect("create leaf src");
    fs::write(
        leaf.join("Cargo.toml"),
        "[package]\nname = \"content-identity-core\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write Cargo.toml");
    fs::write(
        leaf.join("src/lib.rs"),
        r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    )
    .expect("write leaf lib.rs");

    let index_path = tmp.path().join("fleet-index.json");
    let mneme_path = tmp.path().join("fleet-mneme.json");
    let out = run_vein(&[
        "--build-fleet-index",
        index_path.to_str().unwrap(),
        "--emit-mneme",
        mneme_path.to_str().unwrap(),
        "--base-rev",
        "rev-leaf",
        leaf.to_str().unwrap(),
    ]);
    assert_ok(&out, "build-fleet-index --emit-mneme");

    let cmd: Value =
        serde_json::from_str(&fs::read_to_string(&mneme_path).expect("read fleet mneme")).unwrap();
    let prims: Vec<&Value> = records(&cmd)
        .iter()
        .filter(|r| {
            record_type(r) == "entity"
                && payload_entry(r, "entity-type").is_some_and(|v| v["v"] == "canonical_primitive")
        })
        .collect();
    assert_eq!(prims.len(), 1, "expected 1 canonical_primitive entity");
    assert_eq!(
        property(prims[0], "crate-name").unwrap()["v"],
        "content_identity_core"
    );
    assert_eq!(property(prims[0], "fn-name").unwrap()["v"], "is_blake3_hex");
    assert!(
        property(prims[0], "kamacite-function-address").unwrap()["v"]
            .as_str()
            .unwrap()
            .len()
            == 64
    );
}

#[test]
fn semantic_drift_and_fix_all_drift_emit_epistemic_assertions_and_respect_decisions() {
    let tmp = TempDir::new("drift-epistemic");
    let repo_a = tmp.path().join("repo-canon");
    let repo_b = tmp.path().join("repo-weak");
    fs::create_dir_all(repo_a.join("src")).expect("mkdir a");
    fs::create_dir_all(repo_b.join("src")).expect("mkdir b");
    fs::write(
        repo_a.join("Cargo.toml"),
        "[package]\nname = \"repo-canon\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("cargo a");
    fs::write(
        repo_b.join("Cargo.toml"),
        "[package]\nname = \"repo-weak\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("cargo b");
    fs::write(
        repo_a.join("src/lib.rs"),
        r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    )
    .expect("lib a");
    fs::write(
        repo_b.join("src/lib.rs"),
        r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}
"#,
    )
    .expect("lib b");

    let mneme_sd = tmp.path().join("sd-mneme.json");
    let out_sd = run_vein(&[
        "--json",
        "--no-cache",
        "--find-semantic-drift",
        "--emit-mneme",
        mneme_sd.to_str().unwrap(),
        repo_a.to_str().unwrap(),
        repo_b.to_str().unwrap(),
    ]);
    assert_ok(&out_sd, "find-semantic-drift --emit-mneme");

    let cmd_sd: Value =
        serde_json::from_str(&fs::read_to_string(&mneme_sd).expect("read sd mneme")).unwrap();
    let assertions: Vec<&Value> = records(&cmd_sd)
        .iter()
        .filter(|r| {
            record_type(r) == "relation"
                && property(r, "epistemic-kind").is_some_and(|v| v["v"] == "assertion")
                && payload_entry(r, "relation-type")
                    .is_some_and(|v| v["v"] == "strictly_weaker_than")
        })
        .collect();
    assert!(
        !assertions.is_empty(),
        "expected strictly_weaker_than epistemic assertion, got: {cmd_sd}"
    );
    assert!(
        property(assertions[0], "full-input-witness").is_some(),
        "expected full-input-witness on epistemic drift assertion"
    );

    // Now suppress the drift finding with `--mneme-decisions`.
    let decisions_path = tmp.path().join("decisions.json");
    fs::write(
        &decisions_path,
        r#"{
  "decisions": [
    {
      "decision": "rejected",
      "symbol": "is_blake3_hex",
      "rationale": "intentional legacy uppercase acceptance"
    }
  ]
}"#,
    )
    .expect("write decisions");

    let out_filtered = run_vein(&[
        "--json",
        "--no-cache",
        "--find-semantic-drift",
        "--mneme-decisions",
        decisions_path.to_str().unwrap(),
        repo_a.to_str().unwrap(),
        repo_b.to_str().unwrap(),
    ]);
    assert_ok(&out_filtered, "find-semantic-drift --mneme-decisions");
    let filtered_json: Value = serde_json::from_slice(&out_filtered.stdout).unwrap();
    assert_eq!(
        filtered_json["finding_count"], 0,
        "expected --mneme-decisions to suppress rejected drift finding"
    );

    // Also test `--fix-all-drift --emit-mneme` emits a `consolidation_outcome` record.
    let mneme_fix = tmp.path().join("fix-all-mneme.json");
    let out_fix = run_vein(&[
        "--json",
        "--no-cache",
        "--fix-all-drift",
        "--emit-mneme",
        mneme_fix.to_str().unwrap(),
        repo_a.to_str().unwrap(),
        repo_b.to_str().unwrap(),
    ]);
    assert_ok(&out_fix, "fix-all-drift --emit-mneme");
    let cmd_fix: Value =
        serde_json::from_str(&fs::read_to_string(&mneme_fix).expect("read fix mneme")).unwrap();
    let outcomes: Vec<&Value> = records(&cmd_fix)
        .iter()
        .filter(|r| {
            record_type(r) == "entity"
                && payload_entry(r, "entity-type")
                    .is_some_and(|v| v["v"] == "consolidation_outcome")
                && property(r, "epistemic-kind").is_some_and(|v| v["v"] == "outcome")
        })
        .collect();
    assert_eq!(
        outcomes.len(),
        1,
        "expected 1 consolidation_outcome record from --fix-all-drift --emit-mneme"
    );
}

#[test]
fn mneme_decisions_suppresses_scan_seam_and_fails_closed_on_unsupported_modes() {
    let tmp = TempDir::new("decisions-scan");
    let repo = create_clone_repo(tmp.path());
    let decisions_path = tmp.path().join("decisions.json");
    fs::write(
        &decisions_path,
        r#"[
  {
    "decision": "rejected",
    "repo": "clone-repo",
    "path": "src/lib.rs",
    "symbol": "normalize_slug_b",
    "rationale": "kept separate intentionally"
  }
]"#,
    )
    .expect("write decisions");

    let out_raw = run_vein(&["--json", "--no-cache", repo.to_str().unwrap()]);
    assert_ok(&out_raw, "unfiltered scan");
    let raw_json: Value = serde_json::from_slice(&out_raw.stdout).unwrap();
    assert!(
        !raw_json["matches"].as_array().unwrap().is_empty(),
        "expected seam match before decision filtering"
    );

    let out_filtered = run_vein(&[
        "--json",
        "--no-cache",
        "--mneme-decisions",
        decisions_path.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert_ok(&out_filtered, "filtered scan");
    let filtered_json: Value = serde_json::from_slice(&out_filtered.stdout).unwrap();
    assert!(
        filtered_json["matches"].as_array().unwrap().is_empty(),
        "expected --mneme-decisions to suppress rejected seam match"
    );

    // Unsupported mode must fail closed with non-zero exit.
    let out_bad = run_vein(&[
        "--audit-arch",
        "--mneme-decisions",
        decisions_path.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(
        !out_bad.status.success(),
        "expected --mneme-decisions with --audit-arch to fail closed"
    );
    let stderr = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        stderr.contains("--mneme-decisions is not supported with"),
        "unexpected stderr: {stderr}"
    );
}

fn find_real_mneme_binary() -> Option<PathBuf> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("mneme");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let candidate = PathBuf::from(home).join(".local/bin/mneme");
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

#[test]
fn real_mneme_workspace_commit_accepts_v2_lifecycle_and_v3_epistemic_commands() {
    let Some(mneme_bin) = find_real_mneme_binary() else {
        return;
    };
    let tmp = TempDir::new("real-mneme-commit");
    let vault = tmp.path().join("vault");
    let init_out = Command::new(&mneme_bin)
        .args(["workspace", "init"])
        .arg(&vault)
        .output()
        .expect("run mneme workspace init");
    assert_ok(&init_out, "mneme workspace init");
    let mut rev: String =
        serde_json::from_slice::<Value>(&init_out.stdout).expect("init json")["revision"]
            .as_str()
            .expect("revision str")
            .to_owned();

    let commit_cmd = |vault: &Path, cmd_path: &Path, label: &str| -> String {
        let out = Command::new(&mneme_bin)
            .args(["workspace", "commit"])
            .arg(vault)
            .arg(cmd_path)
            .output()
            .expect("run mneme workspace commit");
        assert_ok(&out, label);
        serde_json::from_slice::<Value>(&out.stdout).expect("commit json")["revision"]
            .as_str()
            .expect("commit revision")
            .to_owned()
    };

    // 1. v2 Pass 1 + Pass 2 resolved tombstone with predecessor revision-id.
    let repo = create_clone_repo(tmp.path());
    let state_path = tmp.path().join("state.json");
    let p1_path = tmp.path().join("v2-p1.json");
    let out1 = run_vein(&[
        "--no-cache",
        "--emit-mneme",
        p1_path.to_str().unwrap(),
        "--mneme-prev-state",
        state_path.to_str().unwrap(),
        "--base-rev",
        &rev,
        "--idempotency-key",
        "real-v2-p1",
        repo.to_str().unwrap(),
    ]);
    assert_ok(&out1, "v2 pass 1");
    rev = commit_cmd(&vault, &p1_path, "mneme commit v2 pass 1");

    // Resolve clone -> Pass 2 emits tombstones referencing v1 predecessor revisions.
    fs::write(
        repo.join("src/lib.rs"),
        "pub fn normalize_slug_a(raw: &str) -> String { raw.trim().to_owned() }\n",
    )
    .expect("resolve clone");
    let p2_path = tmp.path().join("v2-p2.json");
    let out2 = run_vein(&[
        "--no-cache",
        "--emit-mneme",
        p2_path.to_str().unwrap(),
        "--mneme-prev-state",
        state_path.to_str().unwrap(),
        "--base-rev",
        &rev,
        "--idempotency-key",
        "real-v2-p2",
        repo.to_str().unwrap(),
    ]);
    assert_ok(&out2, "v2 pass 2");
    rev = commit_cmd(&vault, &p2_path, "mneme commit v2 pass 2 tombstones");

    // 2. v3 FleetLeafIndex canonical primitives + observation entity.
    let leaf = tmp.path().join("tiny-leaf");
    fs::create_dir_all(leaf.join("src")).expect("mkdir leaf");
    fs::write(
        leaf.join("Cargo.toml"),
        "[package]\nname = \"tiny-leaf\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("leaf cargo");
    fs::write(
        leaf.join("src/lib.rs"),
        "pub fn is_blake3_hex(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) }\n",
    )
    .expect("leaf lib");
    let fleet_idx = tmp.path().join("fleet.json");
    let fleet_cmd = tmp.path().join("v3-fleet.json");
    let out3 = run_vein(&[
        "--build-fleet-index",
        fleet_idx.to_str().unwrap(),
        "--emit-mneme",
        fleet_cmd.to_str().unwrap(),
        "--base-rev",
        &rev,
        "--idempotency-key",
        "real-v3-fleet",
        leaf.to_str().unwrap(),
    ]);
    assert_ok(&out3, "v3 fleet index");
    rev = commit_cmd(&vault, &fleet_cmd, "mneme commit v3 fleet primitives");

    // 3. v3 semantic drift assertions + fix-all-drift outcome entity.
    let weak = tmp.path().join("weak-leaf");
    fs::create_dir_all(weak.join("src")).expect("mkdir weak");
    fs::write(
        weak.join("Cargo.toml"),
        "[package]\nname = \"weak-leaf\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("weak cargo");
    fs::write(
        weak.join("src/lib.rs"),
        "pub fn is_blake3_hex(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()) }\n",
    )
    .expect("weak lib");
    let sd_cmd = tmp.path().join("v3-sd.json");
    let out4 = run_vein(&[
        "--no-cache",
        "--find-semantic-drift",
        "--emit-mneme",
        sd_cmd.to_str().unwrap(),
        "--base-rev",
        &rev,
        "--idempotency-key",
        "real-v3-sd",
        leaf.to_str().unwrap(),
        weak.to_str().unwrap(),
    ]);
    assert_ok(&out4, "v3 semantic drift");
    let _sd_rev = commit_cmd(&vault, &sd_cmd, "mneme commit v3 semantic drift");

    // 4. v3 fix-all-drift (emits consolidation_outcome + epistemic assertions) into a fresh vault.
    let vault_fix = tmp.path().join("vault-fix");
    let init_fix_out = Command::new(&mneme_bin)
        .args(["workspace", "init"])
        .arg(&vault_fix)
        .output()
        .expect("run mneme workspace init for fix-all-drift");
    assert_ok(&init_fix_out, "mneme workspace init (fix-all-drift)");
    let fix_base_rev = serde_json::from_slice::<Value>(&init_fix_out.stdout)
        .expect("init fix json")["revision"]
        .as_str()
        .expect("fix base revision")
        .to_owned();

    let fix_cmd = tmp.path().join("v3-fix.json");
    let out5 = run_vein(&[
        "--no-cache",
        "--fix-all-drift",
        "--emit-mneme",
        fix_cmd.to_str().unwrap(),
        "--base-rev",
        &fix_base_rev,
        "--idempotency-key",
        "real-v3-fix",
        leaf.to_str().unwrap(),
        weak.to_str().unwrap(),
    ]);
    assert_ok(&out5, "v3 fix-all-drift");
    let _final_rev = commit_cmd(&vault_fix, &fix_cmd, "mneme commit v3 fix-all-drift");
}
