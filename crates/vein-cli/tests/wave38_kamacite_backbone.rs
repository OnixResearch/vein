//! End-to-end Wave 38 Phase 2 Slice A integration tests for the upgraded Kamacite backbone:
//! 1. `--fix-all-drift --apply --emit-lean-certs ... --verify-compiler-lab --emit-kamacite-receipt ...`
//!    chains `--compiler-lab-audit` into the Kamacite proof-cert receipt with `audit_blake3`
//!    and `cert_blake3` matching `EquivCerts.lean`.
//! 2. `--check-rust-nickel-drift --use-kamacite-nickel --json` evaluates a Nickel contract using
//!    a `let`-bound regex + relative `import` (which static AST parsing alone cannot evaluate)
//!    via Kamacite's sandboxed `export-nickel-contracts` and proves equivalence & drift in Lean 4.
//! 3. `--use-kamacite-nickel` fails closed via `validate_mode_flags` on unsupported modes
//!    (default scan and `--audit-arch`).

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
        let dir = std::env::temp_dir().join(format!(
            "vein-w38-kamacite-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
    }

    fn put(&self, rel: &str, body: &str) -> PathBuf {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("create parent dir");
        }
        fs::write(&p, body).expect("write scratch file");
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

fn w38_kamacite_bin() -> Option<PathBuf> {
    let home = std::env::var_os("HOME")?;
    let p = PathBuf::from(home).join(".cache/kamacite-target-w38/debug/kamacite-validate");
    p.is_file().then_some(p)
}

fn w38_compiler_lab_bin() -> Option<PathBuf> {
    let home = std::env::var_os("HOME")?;
    let p = PathBuf::from(home).join(".cache/compiler-lab-target-w38/debug/compiler-lab");
    p.is_file().then_some(p)
}

#[test]
fn wave38_fix_all_drift_chains_compiler_lab_audit_into_kamacite_receipt() {
    if w38_kamacite_bin().is_none() || w38_compiler_lab_bin().is_none() {
        eprintln!(
            "skipping wave38_fix_all_drift_chains_compiler_lab_audit_into_kamacite_receipt: w38 kamacite-validate or compiler-lab binary absent"
        );
        return;
    }

    let dir = ScratchDir::new("chained-receipt");
    dir.put(
        "src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }\n",
    );
    dir.put(
        "contracts/digest.ncl",
        "let Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-fA-F]{64}$\" s) in { Blake3Hex }\n",
    );

    let cert_path = dir.0.join("proofs/EquivCerts.lean");
    let receipt_path = dir.0.join("receipts/kamacite-receipt.json");

    let out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--fix-all-drift",
            "--apply",
            "--emit-lean-certs",
        ])
        .arg(&cert_path)
        .args(["--verify-compiler-lab", "--emit-kamacite-receipt"])
        .arg(&receipt_path)
        .arg(&dir.0)
        .output()
        .expect("run vein --fix-all-drift");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "vein --fix-all-drift failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    let payload: Value = serde_json::from_str(&stdout).expect("valid vein JSON output");
    assert_eq!(payload["mode"], "fix-all-drift");
    assert_eq!(payload["applied"], true);
    assert_eq!(payload["nickel_repair_count"].as_u64(), Some(1));
    assert_eq!(
        payload["post_fix_proven_equivalent_count"].as_u64(),
        Some(1)
    );
    assert_eq!(payload["post_fix_drifted_count"].as_u64(), Some(0));
    assert!(
        payload["compiler_lab_audit"].is_object(),
        "expected compiler_lab_audit in vein JSON: {payload:#}"
    );
    assert!(cert_path.is_file(), "EquivCerts.lean must exist");
    assert!(receipt_path.is_file(), "Kamacite receipt JSON must exist");

    let receipt_raw = fs::read_to_string(&receipt_path).expect("read Kamacite receipt");
    let receipt_json: Value =
        serde_json::from_str(&receipt_raw).expect("parse Kamacite receipt JSON");
    assert_eq!(
        receipt_json["passed"], true,
        "Kamacite receipt must pass: {receipt_json:#}"
    );

    let chained = &receipt_json["receipt"]["compiler_lab_audit"];
    assert!(
        chained.is_object(),
        "Kamacite receipt must contain chained compiler_lab_audit: {receipt_json:#}"
    );
    let audit_blake3 = chained["audit_blake3"]
        .as_str()
        .expect("chained audit_blake3");
    assert_eq!(
        audit_blake3.len(),
        64,
        "audit_blake3 must be a 64-char BLAKE3 hex digest"
    );
    let cert_blake3 = chained["cert_blake3"]
        .as_str()
        .expect("chained cert_blake3");
    let envelope_hex = receipt_json["receipt"]["cert_envelope"]["source_identity"]["hex"]
        .as_str()
        .expect("cert_envelope source_identity hex");
    assert_eq!(
        cert_blake3, envelope_hex,
        "chained compiler_lab_audit.cert_blake3 must match EquivCerts.lean envelope"
    );
    assert!(
        chained["theorem_count"].as_u64().unwrap_or(0) >= 1,
        "chained compiler_lab_audit must record >= 1 verified theorem: {chained:#}"
    );
}

#[test]
fn wave38_use_kamacite_nickel_evaluates_let_bound_and_imported_contracts_in_lean4() {
    if w38_kamacite_bin().is_none() {
        eprintln!(
            "skipping wave38_use_kamacite_nickel_evaluates_let_bound_and_imported_contracts_in_lean4: w38 kamacite-validate binary absent"
        );
        return;
    }

    // 1. Equivalent pair where Nickel uses a relative `import` + `let`-bound regex concatenation
    //    (cannot be resolved by static AST parsing alone).
    let equiv = ScratchDir::new("kamacite-nickel-equiv");
    equiv.put(
        "src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
    );
    equiv.put("contracts/base.ncl", "{ hex_class = \"[0-9a-f]\" }\n");
    equiv.put(
        "contracts/digest.ncl",
        "let base = import \"./base.ncl\" in\nlet pat = \"^\" ++ base.hex_class ++ \"{64}$\" in\n{\n  Blake3Hex = { regex = pat },\n}\n",
    );

    // Without `--use-kamacite-nickel`, static parsing finds 0 pairs.
    let static_out = Command::new(vein_bin())
        .args(["--no-cache", "--json", "--check-rust-nickel-drift"])
        .arg(&equiv.0)
        .output()
        .expect("run static --check-rust-nickel-drift");
    assert!(static_out.status.success());
    let static_json: Value = serde_json::from_slice(&static_out.stdout).expect("static JSON");
    assert_eq!(
        static_json["finding_count"].as_u64(),
        Some(0),
        "static parser alone should not evaluate imported/let-bound Nickel regexes: {static_json:#}"
    );

    // With `--use-kamacite-nickel`, Kamacite evaluates the import + let-binding and Lean 4 proves equivalence.
    let kamacite_out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--check-rust-nickel-drift",
            "--use-kamacite-nickel",
            "--fail-on-rust-nickel-drift",
        ])
        .arg(&equiv.0)
        .output()
        .expect("run --use-kamacite-nickel equiv");
    let stdout = String::from_utf8_lossy(&kamacite_out.stdout);
    let stderr = String::from_utf8_lossy(&kamacite_out.stderr);
    assert!(
        kamacite_out.status.success(),
        "--use-kamacite-nickel equiv failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let json_ok: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json_ok["proven_equivalent_count"].as_u64(), Some(1));
    assert_eq!(json_ok["drifted_count"].as_u64(), Some(0));

    // 2. Drifted pair: Rust accepts uppercase hex while imported Nickel contract enforces lowercase hex.
    let drifted = ScratchDir::new("kamacite-nickel-drift");
    drifted.put(
        "src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit()) }\n",
    );
    drifted.put("contracts/base.ncl", "{ hex_class = \"[0-9a-f]\" }\n");
    drifted.put(
        "contracts/digest.ncl",
        "let base = import \"./base.ncl\" in\nlet pat = \"^\" ++ base.hex_class ++ \"{64}$\" in\n{\n  Blake3Hex = { regex = pat },\n}\n",
    );

    let drift_out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--check-rust-nickel-drift",
            "--use-kamacite-nickel",
        ])
        .arg(&drifted.0)
        .output()
        .expect("run --use-kamacite-nickel drift");
    let drift_stdout = String::from_utf8_lossy(&drift_out.stdout);
    let drift_stderr = String::from_utf8_lossy(&drift_out.stderr);
    assert!(
        drift_out.status.success(),
        "--use-kamacite-nickel drift failed unexpectedly:\nstdout:\n{drift_stdout}\nstderr:\n{drift_stderr}"
    );
    let json_drift: Value = serde_json::from_str(&drift_stdout).expect("valid drift JSON");
    assert_eq!(json_drift["drifted_count"].as_u64(), Some(1));
    let witness = json_drift["findings"][0]["full_input_witness"]
        .as_str()
        .expect("64-char drift witness");
    assert_eq!(witness.len(), 64);
}

#[test]
fn wave38_use_kamacite_nickel_fails_closed_on_unsupported_modes() {
    let dir = ScratchDir::new("flag-guard");
    dir.put("src/lib.rs", "pub fn id(x: u32) -> u32 { x }\n");

    for (label, extra_args) in [
        ("default scan", vec!["--use-kamacite-nickel"]),
        ("audit-arch", vec!["--audit-arch", "--use-kamacite-nickel"]),
    ] {
        let out = Command::new(vein_bin())
            .args(&extra_args)
            .arg(&dir.0)
            .output()
            .expect("run vein with unsupported --use-kamacite-nickel");
        assert!(
            !out.status.success(),
            "expected --use-kamacite-nickel to fail closed on {label}"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("--use-kamacite-nickel is only supported with --check-rust-nickel-drift or --fix-all-drift"),
            "unexpected stderr for {label}: {stderr}"
        );
    }
}
