//! Wave 15 formal verification tests for `proofs/VeinAcyclicity.lean`:
//! - Pure zero-I/O soundness token audit (`vein_core::extract::check_lean_proof_soundness`)
//!   ensuring zero `sorry`, `admit`, `axiom`, or `sorryAx` tokens.
//! - Real Lean 4 kernel typecheck (`lean proofs/VeinAcyclicity.lean`) verifying exit code 0
//!   with zero warnings and zero errors when Lean 4 is installed.
//! - Compiled `.olean` import + `#print axioms` verification for all main theorems,
//!   asserting zero `sorryAx` and only standard Lean 4 kernel axioms
//!   (`propext`, `Classical.choice`, `Quot.sound`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::extract::check_lean_proof_soundness;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

const ALLOWED_STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

const CHECKED_THEOREMS: &[&str] = &[
    "VeinAcyclicity.import_dag_preserves_acyclic",
    "VeinAcyclicity.import_dag_preserves_acyclic_fresh",
    "VeinAcyclicity.import_dag_cycle_if_back_reach",
    "VeinAcyclicity.delegation_preserves_acyclic",
    "VeinAcyclicity.delegation_cycle_if_back_reach",
    "VeinAcyclicity.extraction_step_decreases_potential",
    "VeinAcyclicity.extraction_terminates",
    "VeinAcyclicity.extraction_bounded_steps",
    "VeinAcyclicity.no_infinite_extraction_chain",
    "VeinAcyclicity.two_pass_fixpoint",
    "VeinAcyclicity.apply_pass_is_extraction_step",
    "VeinAcyclicity.apply_pass_decreases_potential",
    "VeinAcyclicity.bfs_guard_sound",
    "VeinAcyclicity.would_create_cycle_sound",
    "VeinAcyclicity.can_reach_iff_reach",
    "VeinAcyclicity.delegation_with_bfs_guard_preserves_acyclic",
];

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w15-formal-proof-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize workspace root")
}

fn proof_file_path() -> PathBuf {
    repo_root().join("proofs/VeinAcyclicity.lean")
}

fn find_real_lean_binary() -> Option<PathBuf> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("lean");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
}

fn build_lean_path(extra_dir: &Path) -> std::ffi::OsString {
    let mut entries = vec![extra_dir.to_path_buf()];
    if let Some(existing) = std::env::var_os("LEAN_PATH") {
        entries.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(entries).expect("join LEAN_PATH entries")
}

#[test]
fn vein_acyclicity_proof_passes_soundness_token_guard() {
    let proof_path = proof_file_path();
    assert!(
        proof_path.is_file(),
        "missing formal proof file at {}",
        proof_path.display()
    );
    let src = fs::read_to_string(&proof_path).expect("read proofs/VeinAcyclicity.lean");

    assert!(
        check_lean_proof_soundness(None, &src).is_ok(),
        "proofs/VeinAcyclicity.lean failed check_lean_proof_soundness: {:?}",
        check_lean_proof_soundness(None, &src)
    );

    // Confirm all five core theorem names appear in the standalone proof source.
    for required in [
        "theorem import_dag_preserves_acyclic",
        "theorem import_dag_cycle_if_back_reach",
        "theorem delegation_preserves_acyclic",
        "theorem extraction_terminates",
        "theorem extraction_bounded_steps",
        "theorem two_pass_fixpoint",
        "theorem bfs_guard_sound",
        "theorem would_create_cycle_sound",
    ] {
        assert!(
            src.contains(required),
            "expected `{required}` in {}",
            proof_path.display()
        );
    }
}

#[test]
fn vein_acyclicity_proof_typechecks_and_uses_only_standard_axioms() {
    let Some(lean_bin) = find_real_lean_binary() else {
        // Lean 4 is optional on machines without elan; soundness token test above still runs.
        return;
    };

    let proof_path = proof_file_path();
    let check_out = Command::new(&lean_bin)
        .arg(&proof_path)
        .output()
        .expect("invoke lean on proofs/VeinAcyclicity.lean");
    let check_stdout = String::from_utf8_lossy(&check_out.stdout);
    let check_stderr = String::from_utf8_lossy(&check_out.stderr);
    assert!(
        check_out.status.success(),
        "lean failed on {} (status={}):\nstdout:\n{check_stdout}\nstderr:\n{check_stderr}",
        proof_path.display(),
        check_out.status
    );
    assert!(
        check_stdout.trim().is_empty(),
        "expected empty stdout when typechecking {}, got:\n{check_stdout}",
        proof_path.display()
    );
    assert!(
        check_stderr.trim().is_empty(),
        "expected zero warnings/errors on stderr when typechecking {}, got:\n{check_stderr}",
        proof_path.display()
    );

    // Compile `.olean` into a scratch directory and import it from a temporary wrapper
    // that runs `#print axioms` on every verified theorem.
    let scratch = ScratchDir::new("axioms");
    let olean_path = scratch.0.join("VeinAcyclicity.olean");
    let proofs_dir = proof_path.parent().expect("proofs parent dir");
    let compile_out = Command::new(&lean_bin)
        .arg("--root")
        .arg(proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&proof_path)
        .output()
        .expect("compile VeinAcyclicity.olean");
    assert!(
        compile_out.status.success(),
        "lean -o failed (status={}):\nstdout:\n{}\nstderr:\n{}",
        compile_out.status,
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr),
    );
    assert!(olean_path.is_file(), "expected {}", olean_path.display());

    let mut wrapper = String::from("import VeinAcyclicity\n");
    for theorem in CHECKED_THEOREMS {
        wrapper.push_str("#print axioms ");
        wrapper.push_str(theorem);
        wrapper.push('\n');
    }
    let wrapper_path = scratch.0.join("CheckAxioms.lean");
    fs::write(&wrapper_path, &wrapper).expect("write CheckAxioms.lean");

    let axioms_out = Command::new(&lean_bin)
        .env("LEAN_PATH", build_lean_path(&scratch.0))
        .arg(&wrapper_path)
        .output()
        .expect("run lean #print axioms wrapper");
    let axioms_stdout = String::from_utf8_lossy(&axioms_out.stdout);
    let axioms_stderr = String::from_utf8_lossy(&axioms_out.stderr);
    assert!(
        axioms_out.status.success(),
        "axiom audit wrapper failed (status={}):\nstdout:\n{axioms_stdout}\nstderr:\n{axioms_stderr}",
        axioms_out.status
    );
    assert!(
        axioms_stderr.trim().is_empty(),
        "unexpected stderr from axiom audit:\n{axioms_stderr}"
    );
    assert!(
        !axioms_stdout.contains("sorryAx"),
        "forbidden `sorryAx` detected in #print axioms output:\n{axioms_stdout}"
    );

    let lines: Vec<&str> = axioms_stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    assert_eq!(
        lines.len(),
        CHECKED_THEOREMS.len(),
        "expected one #print axioms line per theorem, got:\n{axioms_stdout}"
    );

    for (theorem, line) in CHECKED_THEOREMS.iter().zip(lines.iter()) {
        let prefix = format!("'{theorem}' ");
        assert!(
            line.starts_with(&prefix),
            "expected axiom line for {theorem}, got: {line}"
        );
        if let Some(rest) = line.strip_prefix(&format!("'{theorem}' depends on axioms: [")) {
            let axioms_str = rest
                .strip_suffix(']')
                .unwrap_or_else(|| panic!("malformed axiom list line: {line}"));
            for axiom in axioms_str
                .split(',')
                .map(str::trim)
                .filter(|a| !a.is_empty())
            {
                assert!(
                    ALLOWED_STANDARD_AXIOMS.contains(&axiom),
                    "theorem {theorem} depends on non-standard axiom `{axiom}` in: {line}"
                );
            }
        } else {
            assert_eq!(
                *line,
                format!("'{theorem}' does not depend on any axioms"),
                "unexpected #print axioms format for {theorem}: {line}"
            );
        }
    }
}
