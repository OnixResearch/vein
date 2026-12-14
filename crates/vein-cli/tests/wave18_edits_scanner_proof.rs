//! Wave 18 formal verification tests for `proofs/VeinEditsAndScanner.lean`:
//! - Pure zero-I/O soundness token audit (`vein_core::extract::check_lean_proof_soundness`)
//!   ensuring zero `sorry`, `admit`, `axiom`, or `sorryAx` tokens.
//! - Real Lean 4 kernel typecheck (`lean proofs/VeinEditsAndScanner.lean`) verifying exit code 0
//!   with zero warnings and zero errors when Lean 4 is installed.
//! - Compiled `.olean` import + `#print axioms` verification for every main theorem across
//!   Part A (edit-applier safety & bisection rollback) and Part B (soundness-scanner
//!   completeness), asserting zero `sorryAx` and only standard Lean 4 kernel axioms
//!   (`propext`, `Classical.choice`, `Quot.sound`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::extract::check_lean_proof_soundness;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

const ALLOWED_STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

const CHECKED_THEOREMS: &[&str] = &[
    // Part A — Byte-Addressed Edit Applier & Bisection Rollback Safety
    "VeinEditsAndScanner.apply_empty",
    "VeinEditsAndScanner.apply_single_exact",
    "VeinEditsAndScanner.sumDeleted_le_length",
    "VeinEditsAndScanner.apply_length_add_eq",
    "VeinEditsAndScanner.apply_length_exact",
    "VeinEditsAndScanner.apply_preserves_prefix",
    "VeinEditsAndScanner.apply_preserves_prefix_head",
    "VeinEditsAndScanner.apply_preserves_suffix",
    "VeinEditsAndScanner.apply_preserves_suffix_drop",
    "VeinEditsAndScanner.apply_reverse_eq_forward",
    "VeinEditsAndScanner.apply_disjoint_commutes",
    "VeinEditsAndScanner.sortEdits_perm",
    "VeinEditsAndScanner.sortEdits_sorted",
    "VeinEditsAndScanner.sort_canonical_perm_invariant",
    "VeinEditsAndScanner.snapshot_rollback_lossless",
    "VeinEditsAndScanner.multi_file_rollback_lossless",
    "VeinEditsAndScanner.bisect_keeps_valid",
    "VeinEditsAndScanner.bisect_extends_from_group",
    "VeinEditsAndScanner.bisect_all_valid_single_call",
    "VeinEditsAndScanner.bisect_calls_le_two_sub_one",
    "VeinEditsAndScanner.bisect_exact_filter_of_all",
    "VeinEditsAndScanner.bisect_terminates_and_keeps_valid",
    // Part B — Lean Soundness-Scanner Completeness
    "VeinEditsAndScanner.scanLoop_append_of_normal",
    "VeinEditsAndScanner.scanner_catches_top_level_unsound",
    "VeinEditsAndScanner.scanner_catches_sorryAx_even_after_dot",
    "VeinEditsAndScanner.scanner_ignores_line_comment",
    "VeinEditsAndScanner.scanner_ignores_line_comment_standalone",
    "VeinEditsAndScanner.scanner_ignores_nested_block_comment",
    "VeinEditsAndScanner.scanner_ignores_nested_block_comment_standalone",
    "VeinEditsAndScanner.scanner_ignores_string_literal",
    "VeinEditsAndScanner.scanner_ignores_string_literal_standalone",
    "VeinEditsAndScanner.check_soundness_rejects_new_occurrence",
    "VeinEditsAndScanner.check_soundness_accepts_iff_no_new_occurrence",
    "VeinEditsAndScanner.check_soundness_none_iff_empty",
];

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w18-edits-scanner-proof-{tag}-{}-{seq}",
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
    repo_root().join("proofs/VeinEditsAndScanner.lean")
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
fn vein_edits_and_scanner_proof_passes_soundness_token_guard() {
    let proof_path = proof_file_path();
    assert!(
        proof_path.is_file(),
        "missing formal proof file at {}",
        proof_path.display()
    );
    let src = fs::read_to_string(&proof_path).expect("read proofs/VeinEditsAndScanner.lean");

    assert!(
        check_lean_proof_soundness(None, &src).is_ok(),
        "proofs/VeinEditsAndScanner.lean failed check_lean_proof_soundness: {:?}",
        check_lean_proof_soundness(None, &src)
    );

    for required in [
        "namespace VeinEditsAndScanner",
        "theorem apply_empty",
        "theorem apply_single_exact",
        "theorem apply_length_exact",
        "theorem apply_preserves_prefix",
        "theorem apply_preserves_suffix",
        "theorem apply_reverse_eq_forward",
        "theorem apply_disjoint_commutes",
        "theorem sort_canonical_perm_invariant",
        "theorem snapshot_rollback_lossless",
        "theorem bisect_terminates_and_keeps_valid",
        "theorem scanner_catches_top_level_unsound",
        "theorem scanner_ignores_line_comment",
        "theorem scanner_ignores_nested_block_comment",
        "theorem scanner_ignores_string_literal",
        "theorem check_soundness_rejects_new_occurrence",
    ] {
        assert!(
            src.contains(required),
            "expected `{required}` in {}",
            proof_path.display()
        );
    }
}

#[test]
fn vein_edits_and_scanner_proof_typechecks_and_uses_only_standard_axioms() {
    let Some(lean_bin) = find_real_lean_binary() else {
        // Lean 4 is optional on machines without elan; soundness token test above still runs.
        return;
    };

    let proof_path = proof_file_path();
    let check_out = Command::new(&lean_bin)
        .arg(&proof_path)
        .output()
        .expect("invoke lean on proofs/VeinEditsAndScanner.lean");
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
    let olean_path = scratch.0.join("VeinEditsAndScanner.olean");
    let proofs_dir = proof_path.parent().expect("proofs parent dir");
    let compile_out = Command::new(&lean_bin)
        .arg("--root")
        .arg(proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&proof_path)
        .output()
        .expect("compile VeinEditsAndScanner.olean");
    assert!(
        compile_out.status.success(),
        "lean -o failed (status={}):\nstdout:\n{}\nstderr:\n{}",
        compile_out.status,
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr),
    );
    assert!(olean_path.is_file(), "expected {}", olean_path.display());

    let mut wrapper = String::from("import VeinEditsAndScanner\n");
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
    // Coalesce multi-line wrapped `#print axioms` entries (Lean pretty-prints long lines across
    // continuation lines indented with a leading space).
    let mut entries: Vec<String> = Vec::new();
    for raw_line in axioms_stdout.lines() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('\'') {
            entries.push(trimmed.to_owned());
        } else if let Some(last) = entries.last_mut() {
            last.push(' ');
            last.push_str(trimmed);
        } else {
            panic!("unexpected leading line in #print axioms output: {raw_line}");
        }
    }
    assert_eq!(
        entries.len(),
        CHECKED_THEOREMS.len(),
        "expected one #print axioms entry per theorem, got:\n{axioms_stdout}"
    );

    for (theorem, entry) in CHECKED_THEOREMS.iter().zip(entries.iter()) {
        let prefix = format!("'{theorem}' ");
        assert!(
            entry.starts_with(&prefix),
            "expected axiom entry for {theorem}, got: {entry}"
        );
        if let Some(rest) = entry.strip_prefix(&format!("'{theorem}' depends on axioms: [")) {
            let axioms_str = rest
                .strip_suffix(']')
                .unwrap_or_else(|| panic!("malformed axiom list entry: {entry}"));
            for axiom in axioms_str
                .split(',')
                .map(str::trim)
                .filter(|a| !a.is_empty())
            {
                assert_ne!(
                    axiom, "sorryAx",
                    "forbidden `sorryAx` detected for {theorem} in: {entry}"
                );
                assert!(
                    ALLOWED_STANDARD_AXIOMS.contains(&axiom),
                    "theorem {theorem} depends on non-standard axiom `{axiom}` in: {entry}"
                );
            }
        } else {
            assert_eq!(
                *entry,
                format!("'{theorem}' does not depend on any axioms"),
                "unexpected #print axioms format for {theorem}: {entry}"
            );
        }
    }
}
