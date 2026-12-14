//! Wave 18 formal verification tests for `proofs/VeinAntiUnifySound.lean`:
//! - Pure zero-I/O soundness token audit (`vein_core::extract::check_lean_proof_soundness`)
//!   ensuring zero `sorry`, `admit`, `axiom`, or `sorryAx` tokens.
//! - Real Lean 4 kernel typecheck (`lean proofs/VeinAntiUnifySound.lean`) verifying exit code 0
//!   with zero warnings and zero errors when Lean 4 is installed.
//! - Compiled `.olean` import + `#print axioms` verification for every main theorem
//!   (round-trip left/right, bounded arity, distinct/fresh parameters, binder commutation,
//!   capture-avoidance, `n`-way round-trip, and scope-aware alpha-normalization soundness),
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
    "VeinAntiUnifySound.anti_unify_roundtrip_left",
    "VeinAntiUnifySound.anti_unify_roundtrip_right",
    "VeinAntiUnifySound.anti_unify_arity_bounded",
    "VeinAntiUnifySound.anti_unify_params_distinct",
    "VeinAntiUnifySound.subst_closed_commutes_with_binders",
    "VeinAntiUnifySound.subst_closed_commutes_with_single_subst",
    "VeinAntiUnifySound.fresh_hole_no_capture",
    "VeinAntiUnifySound.anti_unify_no_capture_eval",
    "VeinAntiUnifySound.binder_lhs_never_abstracted",
    "VeinAntiUnifySound.allocHole_dedup_reuses_param",
    "VeinAntiUnifySound.anti_unify_list_roundtrip",
    "VeinAntiUnifySound.anti_unify_list_arity_bounded",
    "VeinAntiUnifySound.anti_unify_list_params_distinct",
    "VeinAntiUnifySound.alpha_norm_eq_implies_eval_eq",
    "VeinAntiUnifySound.alpha_equiv_anti_unify_eval_sound",
];

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Result<Self, String> {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w18-anti-unify-sound-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)
            .map_err(|e| format!("create scratch dir {}: {e}", dir.display()))?;
        Ok(Self(dir))
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> Result<PathBuf, String> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .map_err(|e| format!("canonicalize workspace root: {e}"))
}

fn proof_file_path() -> Result<PathBuf, String> {
    Ok(repo_root()?.join("proofs/VeinAntiUnifySound.lean"))
}

fn find_real_lean_binary() -> Option<PathBuf> {
    if let Some(elan_lean) = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
    {
        return Some(elan_lean);
    }
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("lean");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    None
}

fn build_lean_path(extra_dir: &Path) -> Result<std::ffi::OsString, String> {
    let mut entries = vec![extra_dir.to_path_buf()];
    if let Some(existing) = std::env::var_os("LEAN_PATH") {
        entries.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(entries).map_err(|e| format!("join LEAN_PATH entries: {e}"))
}

#[test]
fn vein_anti_unify_sound_passes_soundness_token_guard() -> Result<(), String> {
    let proof_path = proof_file_path()?;
    assert!(
        proof_path.is_file(),
        "missing formal proof file at {}",
        proof_path.display()
    );
    let src = fs::read_to_string(&proof_path)
        .map_err(|e| format!("read {}: {e}", proof_path.display()))?;

    let audit = check_lean_proof_soundness(None, &src);
    assert!(
        audit.is_ok(),
        "proofs/VeinAntiUnifySound.lean failed check_lean_proof_soundness: {audit:?}"
    );

    for required in [
        "namespace VeinAntiUnifySound",
        "inductive Term where",
        "def freeVars",
        "def boundVars",
        "def subst",
        "def antiUnifyPair",
        "def antiUnifyList",
        "def alphaNorm",
        "def eval",
        "theorem anti_unify_roundtrip_left",
        "theorem anti_unify_roundtrip_right",
        "theorem anti_unify_arity_bounded",
        "theorem anti_unify_params_distinct",
        "theorem subst_closed_commutes_with_binders",
        "theorem fresh_hole_no_capture",
        "theorem anti_unify_list_roundtrip",
        "theorem alpha_norm_eq_implies_eval_eq",
    ] {
        assert!(
            src.contains(required),
            "expected `{required}` in {}",
            proof_path.display()
        );
    }

    Ok(())
}

#[test]
fn vein_anti_unify_sound_typechecks_and_uses_only_standard_axioms() -> Result<(), String> {
    let Some(lean_bin) = find_real_lean_binary() else {
        // Lean 4 is optional on machines without elan; soundness token test above still runs.
        return Ok(());
    };

    let proof_path = proof_file_path()?;
    let check_out = Command::new(&lean_bin)
        .arg(&proof_path)
        .output()
        .map_err(|e| {
            format!(
                "invoke {} on {}: {e}",
                lean_bin.display(),
                proof_path.display()
            )
        })?;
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
    let scratch = ScratchDir::new("axioms")?;
    let olean_path = scratch.0.join("VeinAntiUnifySound.olean");
    let proofs_dir = proof_path
        .parent()
        .ok_or_else(|| format!("proofs path {} has no parent", proof_path.display()))?;
    let compile_out = Command::new(&lean_bin)
        .arg("--root")
        .arg(proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&proof_path)
        .output()
        .map_err(|e| format!("compile VeinAntiUnifySound.olean: {e}"))?;
    assert!(
        compile_out.status.success(),
        "lean -o failed (status={}):\nstdout:\n{}\nstderr:\n{}",
        compile_out.status,
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr),
    );
    assert!(olean_path.is_file(), "expected {}", olean_path.display());

    let mut wrapper = String::from("import VeinAntiUnifySound\n");
    for theorem in CHECKED_THEOREMS {
        wrapper.push_str("#print axioms ");
        wrapper.push_str(theorem);
        wrapper.push('\n');
    }
    let wrapper_path = scratch.0.join("CheckAxioms.lean");
    fs::write(&wrapper_path, &wrapper)
        .map_err(|e| format!("write {}: {e}", wrapper_path.display()))?;

    let axioms_out = Command::new(&lean_bin)
        .env("LEAN_PATH", build_lean_path(&scratch.0)?)
        .arg(&wrapper_path)
        .output()
        .map_err(|e| format!("run lean #print axioms wrapper: {e}"))?;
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
                .ok_or_else(|| format!("malformed axiom list line: {line}"))?;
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

    Ok(())
}
