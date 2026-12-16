//! Wave 38 Phase 2 Slice B: Real cross-repo `compiler-lab` MIR + single-process batch Lean 4
//! integration tests and Lattice fleet-convergence workflow validation.
//!
//! 1. Runs real `compiler-lab validate vein-equiv --emit-mir <SRC.rs>` on a Rust source file
//!    with two algorithmically equivalent pure functions and an impure control function, feeds
//!    the emitted `vein-mir.json` directly into `vein_core::extract::parse_mir_json` +
//!    `find_mir_equivalences` AND `vein --find-algo-equiv --mir-json` end-to-end.
//! 2. Synthesizes two Lean 4 equivalence certificates via `vein_core::extract`, runs real
//!    `compiler-lab validate vein-equiv --cert <A> --cert <B> --json` in single-process batch
//!    mode, and verifies `batch_mode == "single-process-batch"`, `passed == true`,
//!    `axiom_audit_passed == true`, `cert_count == 2`, and `passed_cert_count == 2`.
//! 3. Validates `workflows/fleet-convergence.ncl` and `workflows/proof-carrying-consolidation.ncl`
//!    with `lattice import --check` and verifies `--compiler-lab-audit` wiring in both DAGs.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vein_core::extract::{
    find_mir_equivalences, parse_mir_json, synthesize_lean_equiv_theorem_from_str,
};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "vein-w38-compiler-lab-mir-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn put(&self, rel: &str, contents: &str) -> PathBuf {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, contents).unwrap();
        path
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn vein_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vein")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn find_compiler_lab_bin() -> Option<PathBuf> {
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let w38 = PathBuf::from(&home).join(".cache/compiler-lab-target-w38/debug/compiler-lab");
        if w38.is_file() {
            return Some(w38);
        }
    }
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let candidate = dir.join("compiler-lab");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let local = PathBuf::from(home).join(".local/bin/compiler-lab");
        if local.is_file() {
            return Some(local);
        }
    }
    None
}

fn find_elan_lean() -> Option<PathBuf> {
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let candidate = dir.join("lean");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
}

fn find_lattice_bin() -> Option<PathBuf> {
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let candidate = dir.join("lattice");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join(".local/bin/lattice"))
        .filter(|p| p.is_file())
}

#[test]
fn compiler_lab_emit_mir_feeds_vein_mir_bridge_and_cli_end_to_end() {
    let Some(compiler_lab) = find_compiler_lab_bin() else {
        return;
    };

    let work = ScratchDir::new("emit-mir-e2e");
    let src_path = work.put(
        "src/lib.rs",
        concat!(
            "pub fn sum_a(x: u32, y: u32) -> u32 {\n",
            "    let total = x.wrapping_add(y);\n",
            "    total\n",
            "}\n\n",
            "pub fn sum_b(left: u32, right: u32) -> u32 {\n",
            "    left.wrapping_add(right)\n",
            "}\n\n",
            "pub fn impure_log(x: u32, y: u32) -> u32 {\n",
            "    println!(\"{x}\");\n",
            "    x.wrapping_add(y)\n",
            "}\n",
        ),
    );
    let mir_out = work.0.join("mir-out");

    let emit = Command::new(&compiler_lab)
        .args([
            "validate",
            "vein-equiv",
            "--emit-mir",
            src_path.to_str().unwrap(),
            "--repo",
            "wave38-repo",
            "--crate-name",
            "wave38_mir",
            "--out",
            mir_out.to_str().unwrap(),
            "--min-free-mib",
            "0",
            "--timeout-ms",
            "60000",
            "--json",
        ])
        .output()
        .expect("run compiler-lab validate vein-equiv --emit-mir");

    assert_eq!(
        emit.status.code(),
        Some(0),
        "compiler-lab --emit-mir failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr)
    );

    let mir_json_path = mir_out.join("vein-mir.json");
    assert!(
        mir_json_path.is_file(),
        "expected emitted {}",
        mir_json_path.display()
    );
    let mir_json_str = fs::read_to_string(&mir_json_path).expect("read vein-mir.json");
    let stdout_val: Value =
        serde_json::from_slice(&emit.stdout).expect("parse --emit-mir stdout JSON");
    let file_val: Value = serde_json::from_str(&mir_json_str).expect("parse vein-mir.json");
    assert_eq!(stdout_val, file_val);

    // 1. Direct `vein-core` MIR bridge ingestion + equivalence discovery.
    let summaries = parse_mir_json(&mir_json_str).expect("parse_mir_json must accept emitted MIR");
    assert_eq!(summaries.len(), 3, "expected 3 functions: {summaries:#?}");
    assert!(
        summaries
            .iter()
            .any(|s| s.symbol == "sum_a" && s.is_pure && !s.normalized_mir_ops.is_empty()),
        "sum_a should be pure with non-empty MIR ops: {summaries:#?}"
    );
    assert!(
        summaries
            .iter()
            .any(|s| s.symbol == "sum_b" && s.is_pure && !s.normalized_mir_ops.is_empty()),
        "sum_b should be pure with non-empty MIR ops: {summaries:#?}"
    );
    assert!(
        summaries
            .iter()
            .any(|s| s.symbol == "impure_log" && !s.is_pure),
        "impure_log must fail closed as impure: {summaries:#?}"
    );

    let matches = find_mir_equivalences(&summaries);
    assert_eq!(
        matches.len(),
        1,
        "expected exactly 1 MIR equivalence match between sum_a and sum_b: {matches:#?}"
    );
    let m = &matches[0];
    assert_eq!(m.left_symbol, "sum_a");
    assert_eq!(m.right_symbol, "sum_b");
    assert_eq!(m.signature_key, "(u32, u32) -> u32");
    assert!(!m.mir_blake3.is_empty());
    assert!(m.normalized_op_count >= 2);

    // 2. End-to-end `vein --find-algo-equiv --mir-json` CLI consumption.
    let cli_out = Command::new(vein_bin())
        .args(["--no-cache", "--json", "--find-algo-equiv", "--mir-json"])
        .arg(&mir_json_path)
        .arg(&work.0)
        .output()
        .expect("run vein --find-algo-equiv --mir-json");

    assert!(
        cli_out.status.success(),
        "vein --find-algo-equiv --mir-json failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&cli_out.stdout),
        String::from_utf8_lossy(&cli_out.stderr)
    );
    let cli_json: Value =
        serde_json::from_slice(&cli_out.stdout).expect("parse vein --find-algo-equiv JSON");
    let cli_mir_matches = cli_json["mir_equivalences"]
        .as_array()
        .expect("mir_equivalences must be an array");
    assert!(
        cli_mir_matches
            .iter()
            .any(|item| item["left_symbol"] == "sum_a" && item["right_symbol"] == "sum_b"),
        "vein CLI must surface the real rustc MIR equivalence match: {cli_json:#}"
    );
}

#[test]
fn compiler_lab_batch_lean_audit_verifies_two_vein_synthesized_certs_in_single_process() {
    let (Some(compiler_lab), Some(lean_bin)) = (find_compiler_lab_bin(), find_elan_lean()) else {
        return;
    };

    let cert_a_src = synthesize_lean_equiv_theorem_from_str(
        "pub fn in_range_a(x: u32, lo: u32, hi: u32) -> bool { !(x < lo || x > hi) }",
        "pub fn in_range_b(v: u32, min: u32, max: u32) -> bool { v >= min && v <= max }",
    )
    .expect("vein must synthesize Lean 4 equivalence cert A");

    let cert_b_src = synthesize_lean_equiv_theorem_from_str(
        "pub fn add_a(a: u32, b: u32) -> u32 { a.wrapping_add(b) }",
        "pub fn add_b(x: u32, y: u32) -> u32 { y.wrapping_add(x) }",
    )
    .expect("vein must synthesize Lean 4 equivalence cert B");

    let work = ScratchDir::new("batch-lean-audit");
    let cert_a = work.put("CertA.lean", &cert_a_src);
    let cert_b = work.put("CertB.lean", &cert_b_src);
    let audit_out = work.0.join("batch-audit-out");

    let output = Command::new(&compiler_lab)
        .args([
            "validate",
            "vein-equiv",
            "--cert",
            cert_a.to_str().unwrap(),
            "--cert",
            cert_b.to_str().unwrap(),
            "--lean-bin",
            lean_bin.to_str().unwrap(),
            "--out",
            audit_out.to_str().unwrap(),
            "--min-free-mib",
            "0",
            "--timeout-ms",
            "60000",
            "--json",
        ])
        .output()
        .expect("run compiler-lab batch vein-equiv audit");

    assert_eq!(
        output.status.code(),
        Some(0),
        "single-process batch audit must exit 0:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let report: Value =
        serde_json::from_slice(&output.stdout).expect("parse batch audit JSON stdout");
    assert_eq!(
        report["batch_mode"], "single-process-batch",
        "expected single-process-batch mode: {report:#}"
    );
    assert_eq!(report["batch_fallback_used"], false, "{report:#}");
    assert_eq!(report["passed"], true, "{report:#}");
    assert_eq!(report["axiom_audit_passed"], true, "{report:#}");
    assert_eq!(report["cert_count"], 2, "{report:#}");
    assert_eq!(report["passed_cert_count"], 2, "{report:#}");
    assert_eq!(report["failed_cert_count"], 0, "{report:#}");

    let certs = report["certs"].as_array().expect("certs array");
    assert_eq!(certs.len(), 2, "{report:#}");
    assert_eq!(certs[0]["passed"], true, "{report:#}");
    assert_eq!(certs[1]["passed"], true, "{report:#}");
}

#[test]
fn fleet_convergence_and_pcc_workflows_pass_lattice_check_and_wire_compiler_lab_audit() {
    let root = repo_root();
    let pcc_path = root.join("workflows/proof-carrying-consolidation.ncl");
    let fc_path = root.join("workflows/fleet-convergence.ncl");

    assert!(pcc_path.is_file(), "missing {}", pcc_path.display());
    assert!(fc_path.is_file(), "missing {}", fc_path.display());

    let pcc_text = fs::read_to_string(&pcc_path).expect("read proof-carrying-consolidation.ncl");
    assert!(
        pcc_text.contains("$VEIN_OUT/compiler-lab-audit.json"),
        "proof-carrying-consolidation.ncl must save compiler-lab-audit.json"
    );
    assert!(
        pcc_text.contains("--compiler-lab-audit \"$VEIN_OUT/compiler-lab-audit.json\""),
        "proof-carrying-consolidation.ncl must pass --compiler-lab-audit to kamacite-validate"
    );

    let fc_text = fs::read_to_string(&fc_path).expect("read fleet-convergence.ncl");
    for expected in [
        "(import \"./shared.ncl\")",
        "vein-drift-fix",
        "--fix-all-drift",
        "--diff-base",
        "vein-consolidate",
        "--consolidate-algo-equiv",
        "compiler-lab-batch-audit",
        "validate vein-equiv",
        "--cert",
        "compiler-lab-audit.json",
        "kamacite-evidence-chain",
        "validate-vein-proof-cert",
        "--compiler-lab-audit \"$VEIN_OUT/compiler-lab-audit.json\"",
        "octet-pr-gate",
        "seams",
    ] {
        assert!(
            fc_text.contains(expected),
            "workflows/fleet-convergence.ncl missing `{expected}`"
        );
    }

    let Some(lattice) = find_lattice_bin() else {
        return;
    };

    let scratch = ScratchDir::new("lattice-import-check");
    for (path, workflow_name, expected_name, expected_nodes, expected_edges) in [
        (
            &pcc_path,
            "proof-carrying-consolidation",
            "name: proof-carrying-consolidation",
            "nodes: 6",
            "edges: 5",
        ),
        (
            &fc_path,
            "fleet-convergence",
            "name: fleet-convergence",
            "nodes: 6",
            "edges: 5",
        ),
    ] {
        let import_out = Command::new(&lattice)
            .arg("--data-dir")
            .arg(&scratch.0)
            .arg("import")
            .arg(path)
            .output()
            .expect("run lattice import");
        assert!(
            import_out.status.success(),
            "lattice import failed for {}:\nstdout: {}\nstderr: {}",
            path.display(),
            String::from_utf8_lossy(&import_out.stdout),
            String::from_utf8_lossy(&import_out.stderr)
        );
        let show_out = Command::new(&lattice)
            .arg("--data-dir")
            .arg(&scratch.0)
            .args(["workflow", "show", workflow_name])
            .output()
            .expect("run lattice workflow show");
        assert!(
            show_out.status.success(),
            "lattice workflow show failed for {}:\nstdout: {}\nstderr: {}",
            workflow_name,
            String::from_utf8_lossy(&show_out.stdout),
            String::from_utf8_lossy(&show_out.stderr)
        );
        let stdout = String::from_utf8_lossy(&show_out.stdout);
        assert!(stdout.contains("workflow_revision: blake3:"), "{stdout}");
        assert!(stdout.contains(expected_name), "{stdout}");
        assert!(stdout.contains(expected_nodes), "{stdout}");
        assert!(stdout.contains(expected_edges), "{stdout}");
    }
}
