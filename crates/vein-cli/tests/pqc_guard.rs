use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use vein_core::pqc_guard::{
    DEPRECATED_CLASSICAL_CRYPTO_RULE_ID, evaluate_deprecated_classical_crypto,
};

static NEXT_TEST_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_TEST_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-pqc-guard-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn git(repo: &Path, args: &[&str]) {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo)
        .args(args)
        .output()
        .expect("invoke git");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

fn vein_isolated(env_dir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_vein"));
    cmd.env("HOME", env_dir)
        .env("XDG_CACHE_HOME", env_dir.join(".cache"))
        .env_remove("VEIN_MNEME_GUARDS")
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
        .env_remove("VEIN_CA_STORE")
        .env_remove("VEIN_CAS_DIR");
    cmd
}

#[test]
fn vein_guard_and_pre_commit_catch_deprecated_classical_crypto_in_rust_cargo_and_nickel() {
    let temp = TempDir::new("catches");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(repo.join("config")).expect("mkdir config");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);

    let bad_rs = repo.join("src/legacy_crypto.rs");
    fs::write(
        &bad_rs,
        "\
use p256::ecdsa::SigningKey;
use bls12_381::G1Affine;
use ed25519_dalek::VerifyingKey;
use rustls::crypto::ring::default_provider;

pub fn sign() {
    let _ = ECDSA_P256_SHA256_FIXED;
    let _ = default_provider();
}
",
    )
    .expect("write legacy_crypto.rs");

    let bad_cargo = repo.join("Cargo.toml");
    fs::write(
        &bad_cargo,
        r#"[package]
name = "legacy-demo"
version = "0.1.0"
edition = "2024"

[dependencies]
p256 = "0.13"
ark-bls12-381 = "0.5"
ed25519-dalek = "2.1"
rustls = { version = "0.23", default-features = false, features = ["ring"] }
"#,
    )
    .expect("write Cargo.toml");

    let bad_ncl = repo.join("config/tls.ncl");
    fs::write(
        &bad_ncl,
        r#"{
  curve = "P-256",
  dh_group = "ike-group-22",
  pairing_crate = "bn254",
}
"#,
    )
    .expect("write tls.ncl");

    // 1. `vein guard --json` on Rust source reports deprecated_classical_crypto findings.
    let rs_out = vein_isolated(&env_dir)
        .args(["guard"])
        .arg(&bad_rs)
        .args(["--repo"])
        .arg(&repo)
        .arg("--json")
        .output()
        .expect("run vein guard on Rust");
    assert!(
        rs_out.status.success(),
        "vein guard stderr={}",
        String::from_utf8_lossy(&rs_out.stderr)
    );
    let rs_json: serde_json::Value = serde_json::from_slice(&rs_out.stdout).expect("valid json");
    let rs_findings = rs_json["findings"].as_array().expect("findings array");
    assert!(
        rs_findings.len() >= 5,
        "expected >= 5 PQC findings in Rust: {rs_json:#}"
    );
    for finding in rs_findings {
        assert_eq!(finding["kind"], "mneme-guard");
        assert_eq!(
            finding["mneme_rule_id"],
            DEPRECATED_CLASSICAL_CRYPTO_RULE_ID
        );
        let hint = finding["mneme_replacement_hint"]
            .as_str()
            .unwrap_or_default();
        assert!(
            hint.contains("artifact-auth-mldsa")
                && hint.contains("artifact-auth-slhdsa")
                && hint.contains("aws_lc_rs"),
            "missing CNSA 2.0 remediation hint: {hint}"
        );
    }

    // 2. `vein guard --json` on Cargo.toml catches p256 / ark-bls12-381 / ed25519-dalek / rustls ring.
    let cargo_out = vein_isolated(&env_dir)
        .args(["guard"])
        .arg(&bad_cargo)
        .args(["--repo"])
        .arg(&repo)
        .arg("--json")
        .output()
        .expect("run vein guard on Cargo.toml");
    assert!(
        cargo_out.status.success(),
        "vein guard Cargo.toml stderr={}",
        String::from_utf8_lossy(&cargo_out.stderr)
    );
    let cargo_json: serde_json::Value =
        serde_json::from_slice(&cargo_out.stdout).expect("valid json");
    assert_eq!(
        cargo_json["mneme_guard_count"], 4,
        "expected 4 Cargo.toml PQC findings: {cargo_json:#}"
    );

    // 3. `vein pre-commit` blocks staged Rust + Cargo.toml + Nickel violations.
    git(
        &repo,
        &[
            "add",
            "src/legacy_crypto.rs",
            "Cargo.toml",
            "config/tls.ncl",
        ],
    );
    let pre_commit_out = vein_isolated(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run vein pre-commit");
    assert!(
        !pre_commit_out.status.success(),
        "vein pre-commit must block un-quarantined classical crypto: stdout={}",
        String::from_utf8_lossy(&pre_commit_out.stdout)
    );
    let pc_json: serde_json::Value =
        serde_json::from_slice(&pre_commit_out.stdout).expect("valid json");
    assert_eq!(pc_json["status"], "fail", "{pc_json:#}");
    assert!(
        pc_json["blocking_count"].as_u64().unwrap_or(0) >= 12,
        "expected blocking findings across .rs, Cargo.toml, and .ncl: {pc_json:#}"
    );
}

#[test]
fn vein_pre_commit_zero_false_positives_on_pqc_and_quarantined_interop() {
    let temp = TempDir::new("clean-pqc");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src/interop")).expect("mkdir interop");
    fs::create_dir_all(repo.join("config")).expect("mkdir config");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);

    fs::write(
        repo.join("Cargo.toml"),
        r#"[package]
name = "pqc-clean"
version = "0.1.0"
edition = "2024"

[dependencies]
artifact-auth-mldsa = "0.1"
artifact-auth-slhdsa = "0.1"
blake3 = "1.8"
rustls = { version = "0.23", default-features = false, features = ["aws_lc_rs", "std"] }
# pqc-interop-quarantine: legacy ssh peer verification bridge
ed25519-dalek = "2.1"
"#,
    )
    .expect("write Cargo.toml");

    fs::write(
        repo.join("src/pqc_auth.rs"),
        "\
use artifact_auth_mldsa::MlDsa87Keypair;
use artifact_auth_slhdsa::SlhDsaKeypair;
use rustls::crypto::aws_lc_rs;

pub fn hash_blob(data: &[u8]) -> [u8; 32] {
    let _provider = aws_lc_rs::default_provider();
    *blake3::hash(data).as_bytes()
}
",
    )
    .expect("write pqc_auth.rs");

    fs::write(
        repo.join("src/interop/legacy_peer.rs"),
        "\
use ed25519_dalek::VerifyingKey;
use rustls::crypto::ring::default_provider;

pub fn legacy_interop_adapter() {
    let _ = default_provider();
}
",
    )
    .expect("write interop/legacy_peer.rs");

    fs::write(
        repo.join("src/annotated_bridge.rs"),
        "\
// pqc-interop-quarantine: legacy peer verification required until Q4 cutover
use ed25519_dalek::VerifyingKey;
",
    )
    .expect("write annotated_bridge.rs");

    fs::write(
        repo.join("config/pqc.ncl"),
        r#"{
  sig = "ML-DSA-87",
  backup = "SLH-DSA",
  hash = "blake3",
  tls_provider = "aws_lc_rs",
  kem = ["X25519MLKEM768", "MLKEM1024"],
}
"#,
    )
    .expect("write pqc.ncl");

    git(
        &repo,
        &[
            "add",
            "Cargo.toml",
            "src/pqc_auth.rs",
            "src/interop/legacy_peer.rs",
            "src/annotated_bridge.rs",
            "config/pqc.ncl",
        ],
    );

    let out = vein_isolated(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run vein pre-commit on clean PQC + quarantined interop repo");
    assert!(
        out.status.success(),
        "clean PQC + quarantined interop must pass with zero false positives: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid json");
    assert_eq!(json["status"], "pass", "{json:#}");
    assert_eq!(json["mneme_guard_count"], 0, "{json:#}");
}

#[test]
fn deprecated_classical_crypto_evaluator_is_sub_2ms_on_typical_source() {
    let mut big_src = String::from("use artifact_auth_mldsa::MlDsa87Keypair;\n");
    for i in 0..200 {
        big_src.push_str(&format!(
            "pub fn helper_{i}(data: &[u8]) -> [u8; 32] {{ *blake3::hash(data).as_bytes() }}\n"
        ));
    }
    // Warm up once, then time 10 evaluations and check average < 2ms.
    let _ = evaluate_deprecated_classical_crypto("crates/app/src/lib.rs", &big_src);
    let started = Instant::now();
    for _ in 0..10 {
        let hits = evaluate_deprecated_classical_crypto("crates/app/src/lib.rs", &big_src);
        assert!(hits.is_empty());
    }
    let avg_micros = started.elapsed().as_micros() / 10;
    assert!(
        avg_micros < 2_000,
        "expected <2ms average evaluation latency, got {avg_micros}us"
    );
}
