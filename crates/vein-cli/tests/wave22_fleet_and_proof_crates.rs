//! End-to-end Wave 22 integration tests:
//! 1. Proof-carrying shared crates: `crates/<shared>/proofs/EquivCerts.lean` checked directly
//!    by the real Lean 4 kernel (0 `sorry` / 0 `axiom`), `#![no_std]` `witness_tests` passing
//!    `cargo test`, and automatic parameterized base-helper synthesis (`40` vs `64` -> `len: usize`).
//! 2. Cross-repo `--fleet-leaf-repo` consolidation delegating directly to an external owned
//!    leaf crate with Lean 4 equivalence verification and without scaffolding a local crate.
//! 3. Zero-false-positive domain-affinity `--fail-on-weaker-drift` (suppressing cross-domain
//!    `is_valid_derivation_name` vs `identifier` unless `--drift-include-cross-domain`) and
//!    content-addressed `DriftProbeCache` hits on repeat runs.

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
            std::env::temp_dir().join(format!("vein-w22-cli-{tag}-{}-{seq}", std::process::id()));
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

fn find_lean_bin() -> PathBuf {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("lean");
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    let home = std::env::var_os("HOME").expect("HOME set");
    let elan = PathBuf::from(home).join(".elan/bin/lean");
    assert!(
        elan.is_file(),
        "lean binary not found at {}",
        elan.display()
    );
    elan
}

#[test]
fn wave22_proof_cert_witness_tests_and_auto_synthesized_param_base() {
    let dir = ScratchDir::new("proof-cert-synth");
    dir.put(
        "Cargo.toml",
        concat!(
            "[workspace]\n",
            "resolver = \"2\"\n",
            "members = [\n",
            "  \"crates/core-a\",\n",
            "  \"crates/core-b\",\n",
            "  \"crates/app-drift\",\n",
            "]\n\n",
            "[workspace.package]\n",
            "version = \"0.1.0\"\n",
            "edition = \"2021\"\n",
            "license = \"MIT\"\n",
        ),
    );
    dir.put(
        "crates/core-a/Cargo.toml",
        "[package]\nname = \"core-a\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    dir.put(
        "crates/core-a/src/lib.rs",
        concat!(
            "#![no_std]\n",
            "pub fn is_sha1_hex(v: &str) -> bool {\n",
            "    v.len() == 40 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))\n",
            "}\n\n",
            "pub fn is_blake3_hex(v: &str) -> bool {\n",
            "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n",
        ),
    );
    dir.put(
        "crates/core-b/Cargo.toml",
        "[package]\nname = \"core-b\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    dir.put(
        "crates/core-b/src/lib.rs",
        concat!(
            "#![no_std]\n",
            "pub fn valid_sha1(s: &str) -> bool {\n",
            "    s.len() == 40 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n",
            "}\n\n",
            "pub fn valid_blake3(s: &str) -> bool {\n",
            "    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))\n",
            "}\n",
        ),
    );
    dir.put(
        "crates/app-drift/Cargo.toml",
        "[package]\nname = \"app-drift\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    dir.put(
        "crates/app-drift/src/lib.rs",
        concat!(
            "pub fn is_blake3_hex(v: &str) -> bool {\n",
            "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit())\n",
            "}\n",
        ),
    );

    let out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--consolidate-algo-equiv",
            "--shared-crate-name",
            "digest-core",
            "--adopt-drift",
            "--apply",
            "--verify",
        ])
        .arg(&dir.0)
        .output()
        .expect("run wave22 consolidate");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "consolidate failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["applied"], Value::Bool(true));
    assert!(
        json["synthesized_base_helpers"].as_u64().unwrap_or(0) >= 1,
        "expected auto-synthesized parameterized base helper from 40 vs 64: {json:#}"
    );
    assert!(
        json["emitted_witness_tests"].as_u64().unwrap_or(0) >= 1,
        "expected witness regression tests for adopted uppercase-hex drift: {json:#}"
    );
    let cert_rel = json["proof_cert_path"]
        .as_str()
        .expect("proof_cert_path emitted");
    assert_eq!(cert_rel, "crates/digest-core/proofs/EquivCerts.lean");

    // Verify the emitted Lean 4 certificate directly with the real Lean 4 kernel!
    let cert_path = dir.0.join(cert_rel);
    let cert_src = fs::read_to_string(&cert_path).expect("read EquivCerts.lean");
    assert!(
        !cert_src.contains("sorry"),
        "EquivCerts.lean must have 0 sorry"
    );
    assert!(
        !cert_src.contains("axiom "),
        "EquivCerts.lean must have 0 axioms"
    );
    let lean_out = Command::new(find_lean_bin())
        .arg(&cert_path)
        .output()
        .expect("run lean on EquivCerts.lean");
    assert!(
        lean_out.status.success(),
        "EquivCerts.lean failed Lean 4 kernel check:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&lean_out.stdout),
        String::from_utf8_lossy(&lean_out.stderr)
    );

    // Verify `#![no_std]` crate compiles cleanly under `-D warnings` and witness_tests pass!
    let shared_src = fs::read_to_string(dir.0.join("crates/digest-core/src/lib.rs")).unwrap();
    assert!(
        shared_src.contains("mod witness_tests"),
        "expected witness_tests in digest-core:\n{shared_src}"
    );
    let check_out = Command::new("cargo")
        .args(["check", "--workspace", "--all-targets"])
        .current_dir(&dir.0)
        .env("RUSTFLAGS", "-D warnings")
        .output()
        .expect("cargo check -D warnings");
    assert!(
        check_out.status.success(),
        "workspace failed -D warnings:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let test_out = Command::new("cargo")
        .args(["test", "-p", "digest-core", "--lib"])
        .current_dir(&dir.0)
        .output()
        .expect("cargo test digest-core");
    assert!(
        test_out.status.success(),
        "digest-core witness_tests failed:\n{}",
        String::from_utf8_lossy(&test_out.stderr)
    );
}

#[test]
fn wave22_cross_repo_fleet_leaf_consolidation() {
    let leaf = ScratchDir::new("fleet-leaf");
    leaf.put(
        "Cargo.toml",
        "[package]\nname = \"leaf-digest\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    leaf.put(
        "src/lib.rs",
        concat!(
            "#![no_std]\n",
            "pub fn is_blake3_hex(v: &str) -> bool {\n",
            "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))\n",
            "}\n",
        ),
    );

    let app = ScratchDir::new("fleet-consumer");
    app.put(
        "Cargo.toml",
        "[package]\nname = \"app-consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\n",
    );
    app.put(
        "src/lib.rs",
        concat!(
            "pub fn verify_hash(s: &str) -> bool {\n",
            "    if s.len() != 64 { return false; }\n",
            "    for b in s.bytes() {\n",
            "        if !matches!(b, b'0'..=b'9' | b'a'..=b'f') {\n",
            "            return false;\n",
            "        }\n",
            "    }\n",
            "    true\n",
            "}\n",
        ),
    );

    let out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--consolidate-algo-equiv",
            "--no-proof-cert",
            "--fleet-leaf-repo",
        ])
        .arg(&leaf.0)
        .args(["--apply", "--verify"])
        .arg(&app.0)
        .output()
        .expect("run cross-repo fleet-leaf consolidation");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "fleet-leaf consolidate failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["applied"], Value::Bool(true));
    assert!(
        json["rewritten_functions"].as_u64().unwrap_or(0) >= 1,
        "{json:#}"
    );
    assert!(
        !app.0.join("crates/vein-shared-core").exists(),
        "must not scaffold a duplicate local shared crate when delegating to external fleet leaf"
    );
    let app_lib = fs::read_to_string(app.0.join("src/lib.rs")).unwrap();
    assert!(
        app_lib.contains("leaf_digest::is_blake3_hex(s)"),
        "expected direct delegation to leaf_digest::is_blake3_hex:\n{app_lib}"
    );
}

#[test]
fn wave22_domain_affinity_drift_gate_and_persistent_probe_cache() {
    let dir = ScratchDir::new("drift-domain-cache");
    let cache_dir = ScratchDir::new("xdg-cache");

    // 3 strict `identifier` functions vs 2 looser `is_valid_derivation_name` functions allowing `?`:
    // Distinct domain names -> NOT high-confidence by default, YES with `--drift-include-cross-domain`.
    for i in 1..=3 {
        dir.put(
            &format!("crates/id-{i}/src/lib.rs"),
            "pub fn identifier(s: &str) -> bool { !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_') }\n",
        );
    }
    for i in 1..=2 {
        dir.put(
            &format!("crates/drv-{i}/src/lib.rs"),
            "pub fn is_valid_derivation_name(s: &str) -> bool { !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b == b'?') }\n",
        );
    }

    // Run 1 (cold cache): default domain-affinity mode exits 0 (no false positive!).
    let run1 = Command::new(vein_bin())
        .args(["--json", "--find-semantic-drift", "--fail-on-weaker-drift"])
        .arg(&dir.0)
        .env("XDG_CACHE_HOME", &cache_dir.0)
        .output()
        .expect("run1 drift");
    let stdout1 = String::from_utf8_lossy(&run1.stdout);
    let stderr1 = String::from_utf8_lossy(&run1.stderr);
    assert!(
        run1.status.success(),
        "cross-domain diff must NOT fail default --fail-on-weaker-drift:\nstdout:\n{stdout1}\nstderr:\n{stderr1}"
    );
    let json1: Value = serde_json::from_str(&stdout1).expect("valid JSON");
    assert_eq!(json1["high_confidence_weaker_count"].as_u64(), Some(0));
    assert!(
        json1["cache_misses"].as_u64().unwrap_or(0) >= 1,
        "{json1:#}"
    );
    assert_eq!(json1["cache_hits"].as_u64(), Some(0));

    // Run 2 (warm cache): hits DriftProbeCache with 0 misses!
    let run2 = Command::new(vein_bin())
        .args(["--json", "--find-semantic-drift", "--fail-on-weaker-drift"])
        .arg(&dir.0)
        .env("XDG_CACHE_HOME", &cache_dir.0)
        .output()
        .expect("run2 drift cached");
    assert!(run2.status.success());
    let json2: Value = serde_json::from_str(&String::from_utf8_lossy(&run2.stdout)).unwrap();
    assert!(json2["cache_hits"].as_u64().unwrap_or(0) >= 1, "{json2:#}");
    assert_eq!(json2["cache_misses"].as_u64(), Some(0));

    // Run 3: explicit `--drift-include-cross-domain --fail-on-weaker-drift` fails non-zero (and hits cache!).
    let run3 = Command::new(vein_bin())
        .args([
            "--json",
            "--find-semantic-drift",
            "--fail-on-weaker-drift",
            "--drift-include-cross-domain",
        ])
        .arg(&dir.0)
        .env("XDG_CACHE_HOME", &cache_dir.0)
        .output()
        .expect("run3 cross-domain");
    assert!(
        !run3.status.success(),
        "--drift-include-cross-domain must fail non-zero on cross-domain weaker drift"
    );
    let json3: Value = serde_json::from_str(&String::from_utf8_lossy(&run3.stdout)).unwrap();
    assert!(json3["high_confidence_weaker_count"].as_u64().unwrap_or(0) >= 1);
    assert!(json3["cache_hits"].as_u64().unwrap_or(0) >= 1);
}
