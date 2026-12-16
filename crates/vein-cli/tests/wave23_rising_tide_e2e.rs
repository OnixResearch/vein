//! End-to-end Wave 23 Rising-Tide integration tests:
//! 1. `--check-rust-nickel-drift --fail-on-rust-nickel-drift`: real Lean 4 equivalence proof
//!    (`ProvenEquivalent` -> exit 0) and drift counterexample (`StrictlyWeaker` Nickel regex
//!    with 64-char witness -> exit non-zero).
//! 2. `--find-semantic-drift --sarif --diff-base <REV>`: valid SARIF 2.1.0 with inline
//!    witnesses filtered strictly to PR-changed files.
//! 3. `--find-algo-equiv --sarif --emit-kani-harnesses <DIR> --mir-json <PATH>`: emits
//!    valid `#[kani::proof]` harnesses, `compiler-lab-equiv.json`, MIR equivalences, and SARIF.
//! 4. Full 3-repo closed loop (`vein --consolidate-algo-equiv --config .vein.toml --auto-rustfmt
//!    --verify-compiler-lab --emit-kamacite-receipt`) when `compiler-lab` and `kamacite-validate`
//!    binaries are available!

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("vein-w23-e2e-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn put(&self, rel: &str, body: &str) -> PathBuf {
        let p = self.0.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, body).unwrap();
        p
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn vein_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_vein"))
}

fn git(dir: &std::path::Path, args: &[&str]) {
    let out = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .expect("run git");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn wave23_cli_rust_nickel_drift_passes_on_equiv_and_fails_on_weaker_regex() {
    let equiv = ScratchDir::new("rn-equiv");
    equiv.put(
        "src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
    );
    equiv.put(
        "contracts/digest.ncl",
        "let Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-f]{64}$\" s) in { Blake3Hex }\n",
    );

    let out_ok = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--check-rust-nickel-drift",
            "--fail-on-rust-nickel-drift",
        ])
        .arg(&equiv.0)
        .output()
        .expect("run --check-rust-nickel-drift equiv");
    let stdout_ok = String::from_utf8_lossy(&out_ok.stdout);
    assert!(
        out_ok.status.success(),
        "equivalent Rust+Nickel must exit 0:\nstdout:\n{stdout_ok}\nstderr:\n{}",
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let json_ok: Value = serde_json::from_str(&stdout_ok).expect("valid JSON");
    assert_eq!(json_ok["proven_equivalent_count"].as_u64(), Some(1));
    assert_eq!(json_ok["drifted_count"].as_u64(), Some(0));

    let drifted = ScratchDir::new("rn-drift");
    drifted.put(
        "src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }\n",
    );
    drifted.put(
        "contracts/digest.ncl",
        "let Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-fA-F]{64}$\" s) in { Blake3Hex }\n",
    );

    let out_fail = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--check-rust-nickel-drift",
            "--fail-on-rust-nickel-drift",
        ])
        .arg(&drifted.0)
        .output()
        .expect("run --check-rust-nickel-drift drifted");
    let stdout_fail = String::from_utf8_lossy(&out_fail.stdout);
    assert!(
        !out_fail.status.success(),
        "drifted Rust+Nickel must fail non-zero:\nstdout:\n{stdout_fail}"
    );
    let json_fail: Value = serde_json::from_str(&stdout_fail).expect("valid JSON");
    assert_eq!(json_fail["drifted_count"].as_u64(), Some(1));
    let witness = json_fail["findings"][0]["full_input_witness"]
        .as_str()
        .expect("64-char witness");
    assert_eq!(witness.len(), 64);
}

#[test]
fn wave23_pr_diff_base_and_sarif_for_drift_and_algo_equiv_with_kani_and_mir() {
    let dir = ScratchDir::new("pr-sarif-kani-mir");
    dir.put(
        "crates/a/src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }\n",
    );
    dir.put(
        "crates/b/src/lib.rs",
        "pub fn valid_digest(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
    );
    git(&dir.0, &["init", "-q"]);
    git(&dir.0, &["config", "user.email", "test@example.com"]);
    git(&dir.0, &["config", "user.name", "Test"]);
    git(&dir.0, &["add", "-A"]);
    git(&dir.0, &["commit", "-q", "-m", "base"]);

    // PR introduces a buggy uppercase-hex copy in crates/c/src/lib.rs (uncommitted/new commit).
    dir.put(
        "crates/c/src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit()) }\n",
    );
    git(&dir.0, &["add", "-A"]);
    git(&dir.0, &["commit", "-q", "-m", "pr-drift"]);

    let drift_sarif = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--sarif",
            "--find-semantic-drift",
            "--diff-base",
            "HEAD~1",
            "--fail-on-weaker-drift",
        ])
        .arg(&dir.0)
        .output()
        .expect("run drift sarif");
    assert!(!drift_sarif.status.success(), "must fail on PR drift");
    let sarif: Value = serde_json::from_slice(&drift_sarif.stdout).expect("valid SARIF 2.1.0 JSON");
    assert_eq!(sarif["version"], "2.1.0");
    let results = sarif["runs"][0]["results"].as_array().unwrap();
    assert_eq!(
        results.len(),
        1,
        "only PR-touched drift site reported: {sarif:#}"
    );
    assert_eq!(results[0]["level"], "error");
    let witness = results[0]["properties"]["full_input_witness"]
        .as_str()
        .expect("SARIF properties.full_input_witness must be a string");
    assert_eq!(witness.len(), 64, "witness must be 64 chars: {sarif:#}");
    assert!(
        witness.bytes().all(|b| b.is_ascii_hexdigit())
            && witness.bytes().any(|b| b.is_ascii_uppercase()),
        "witness must be an uppercase-containing 64-hex string: {sarif:#}"
    );
    assert!(
        results[0]["message"]["text"]
            .as_str()
            .unwrap()
            .contains(witness),
        "SARIF message must include concrete witness: {sarif:#}"
    );

    // Kani harness + MIR JSON + SARIF for `--find-algo-equiv`
    let mir_path = dir.put(
        "mir.json",
        r#"[
          {"repo":"r","crate_name":"a","symbol":"norm_a","path":"a.rs","line":1,"param_types":["&str"],"return_type":"bool","is_pure":true,"has_mut_ref":false,"normalized_mir_ops":["len($0)","eq($1,64)"],"resolved_adt_fields":{}},
          {"repo":"r","crate_name":"b","symbol":"norm_b","path":"b.rs","line":1,"param_types":["&str"],"return_type":"bool","is_pure":true,"has_mut_ref":false,"normalized_mir_ops":["len($0)","eq($1,64)"],"resolved_adt_fields":{}}
        ]"#,
    );
    let kani_dir = dir.0.join("kani-out");
    let algo_out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--find-algo-equiv",
            "--emit-kani-harnesses",
        ])
        .arg(&kani_dir)
        .arg("--mir-json")
        .arg(&mir_path)
        .arg(&dir.0)
        .output()
        .expect("run algo-equiv kani+mir");
    assert!(
        algo_out.status.success(),
        "algo-equiv failed: {}",
        String::from_utf8_lossy(&algo_out.stderr)
    );
    let algo_json: Value = serde_json::from_slice(&algo_out.stdout).expect("valid JSON");
    assert!(
        algo_json["mir_equivalences"]
            .as_array()
            .is_some_and(|a| !a.is_empty()),
        "expected MIR equivalence: {algo_json:#}"
    );
    assert!(
        algo_json["emitted_kani_harnesses"]
            .as_array()
            .is_some_and(|a| !a.is_empty()),
        "expected Kani harnesses: {algo_json:#}"
    );
    assert!(kani_dir.join("compiler-lab-equiv.json").is_file());

    // SARIF mode for `--find-algo-equiv`
    let algo_sarif_out = Command::new(vein_bin())
        .args(["--no-cache", "--sarif", "--find-algo-equiv"])
        .arg(&dir.0)
        .output()
        .expect("run algo-equiv sarif");
    assert!(algo_sarif_out.status.success());
    let algo_sarif: Value =
        serde_json::from_slice(&algo_sarif_out.stdout).expect("valid algo-equiv SARIF");
    assert_eq!(algo_sarif["version"], "2.1.0");
}

#[test]
fn wave23_consolidate_with_vein_toml_recipe_compiler_lab_and_kamacite() {
    let dir = ScratchDir::new("rising-tide-loop");
    dir.put(
        "Cargo.toml",
        concat!(
            "[workspace]\n",
            "resolver = \"2\"\n",
            "members = [\"crates/a\", \"crates/b\"]\n\n",
            "[workspace.package]\n",
            "version = \"0.1.0\"\n",
            "edition = \"2021\"\n",
            "license = \"MIT\"\n",
        ),
    );
    dir.put(
        ".vein.toml",
        concat!(
            "[consolidate]\n",
            "shared_crate_name = \"recipe-digest-core\"\n",
            "auto_rustfmt = true\n",
            "[consolidate.canonical]\n",
            "is_blake3_hex = \"canonical_b3_hex\"\n",
        ),
    );
    dir.put(
        "crates/a/Cargo.toml",
        "[package]\nname = \"a\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    dir.put(
        "crates/a/src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }\n",
    );
    dir.put(
        "crates/b/Cargo.toml",
        "[package]\nname = \"b\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    dir.put(
        "crates/b/src/lib.rs",
        concat!(
            "pub fn check_b3(s: &str) -> bool {\n",
            "    if s.len() != 64 { return false; }\n",
            "    for b in s.bytes() {\n",
            "        if !matches!(b, b'0'..=b'9' | b'a'..=b'f') { return false; }\n",
            "    }\n",
            "    true\n",
            "}\n",
        ),
    );

    let cfg_path = dir.0.join(".vein.toml");
    let receipt_path = dir.0.join("kamacite-receipt.json");
    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let has_clab = home
        .join(".cache/compiler-lab-target-w23/debug/compiler-lab")
        .is_file();
    let has_kamacite = home
        .join(".cache/kamacite-target-w23/debug/kamacite-validate")
        .is_file();

    let mut cmd = Command::new(vein_bin());
    cmd.args(["--no-cache", "--json", "--config"])
        .arg(&cfg_path)
        .args(["--consolidate-algo-equiv", "--apply", "--verify"]);
    if has_clab {
        cmd.arg("--verify-compiler-lab");
    }
    if has_kamacite {
        cmd.arg("--emit-kamacite-receipt").arg(&receipt_path);
    }
    cmd.arg(&dir.0);

    let out = cmd.output().expect("run 3-repo closed loop");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "3-repo consolidation failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["shared_crate_name"], "recipe-digest-core");
    let shared_lib =
        fs::read_to_string(dir.0.join("crates/recipe-digest-core/src/lib.rs")).unwrap();
    assert!(
        shared_lib.contains("pub fn canonical_b3_hex("),
        "canonical override from .vein.toml must rename helper:\n{shared_lib}"
    );
    // Cost-guided canonical selector must pick the concise iterator expression over the `for` loop!
    assert!(
        !shared_lib.contains("for b in"),
        "cost-guided selector must prefer concise iterator body over for-loop:\n{shared_lib}"
    );
    if has_clab {
        assert!(
            json["compiler_lab_report"].is_object(),
            "compiler-lab axiom audit report must be populated: {json:#}"
        );
    }
    if has_kamacite {
        assert!(receipt_path.is_file(), "kamacite receipt must be written");
        let receipt: Value =
            serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
        assert_eq!(receipt["passed"], Value::Bool(true), "{receipt:#}");
        let proj = &receipt["receipt"]["valence_projection"];
        assert_eq!(
            proj["shared_crate_name"], "recipe-digest-core",
            "{receipt:#}"
        );
        assert_eq!(proj["sorry_count"], 0, "{receipt:#}");
        assert_eq!(proj["custom_axiom_count"], 0, "{receipt:#}");
    }
}
