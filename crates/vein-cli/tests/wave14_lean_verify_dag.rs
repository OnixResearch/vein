//! End-to-end Wave 14 Lean 4 kernel soundness guard, standalone Elan verification,
//! and closed-loop Lattice proof-generation DAG tests.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "vein-w14-verify-dag-{tag}-{}-{seq}",
            std::process::id()
        ));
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

fn elan_lean_available() -> bool {
    env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .is_some_and(|p| p.is_file())
}

/// Build a `PATH` string with every `.elan/bin` directory stripped out so tests prove
/// `vein --verify-lake` discovers `$HOME/.elan/bin/lean` automatically.
fn path_without_elan() -> String {
    let cur = env::var_os("PATH").unwrap_or_default();
    let filtered: Vec<PathBuf> = env::split_paths(&cur)
        .filter(|dir| {
            let s = dir.to_string_lossy();
            !s.contains(".elan")
        })
        .collect();
    env::join_paths(&filtered)
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|_| "/usr/bin:/bin".to_owned())
}

fn exec_vein_with_path(args: &[&str], custom_path: Option<&str>) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_vein"));
    cmd.arg("--no-cache").args(args);
    if let Some(p) = custom_path {
        cmd.env("PATH", p);
    }
    cmd.output().unwrap()
}

fn parse_json(out: &std::process::Output) -> Value {
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON stdout (status={}, err={e}):\nstdout: {}\nstderr: {}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn write_replace_edit(
    edits_file: &Path,
    repo_name: &str,
    rel_path: &str,
    start_byte: usize,
    end_byte: usize,
    replacement: &str,
) {
    let payload = serde_json::json!([
        {
            "repo": repo_name,
            "path": rel_path,
            "kind": "replace-span",
            "start_byte": start_byte,
            "end_byte": end_byte,
            "replacement": replacement,
            "description": "wave14 soundness test edit"
        }
    ]);
    fs::write(edits_file, serde_json::to_string_pretty(&payload).unwrap()).unwrap();
}

#[test]
fn verify_lake_soundness_guard_rejects_sorry_admit_axiom_and_allows_comments_strings() {
    let root = ScratchDir::new("soundness-cli");
    let orig = concat!(
        "theorem add_zero_ok (n : Nat) : n + 0 = n := by\n",
        "  omega\n",
    );
    let lean_file = root.put("lean/Proof.lean", orig);
    let edits_path = root.0.join("edits.json");
    let repo_arg = root.0.to_str().unwrap();
    let edits_arg = edits_path.to_str().unwrap();
    let stripped_path = path_without_elan();

    // 1. Introducing `sorry` is rejected by the soundness guard and rolled back byte-for-byte
    //    even though `lean` itself exits 0 with a warning on `sorry`.
    for (label, bad_src) in [
        (
            "sorry",
            "theorem add_zero_ok (n : Nat) : n + 0 = n := by\n  sorry\n",
        ),
        (
            "admit",
            "theorem add_zero_ok (n : Nat) : n + 0 = n := by\n  admit\n",
        ),
        (
            "axiom",
            "axiom cheated : False\ntheorem add_zero_ok (n : Nat) : n + 0 = n := by\n  omega\n",
        ),
    ] {
        write_replace_edit(
            &edits_path,
            "demo",
            "lean/Proof.lean",
            0,
            orig.len(),
            bad_src,
        );
        let out = exec_vein_with_path(
            &[
                "--json",
                "--apply-edits",
                edits_arg,
                "--verify-lake",
                repo_arg,
            ],
            Some(&stripped_path),
        );
        assert!(
            !out.status.success(),
            "{label} edit must fail --verify-lake: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let json = parse_json(&out);
        assert_eq!(json["status"], "rolled-back", "{label}: {json}");
        let err = json["error"].as_str().unwrap_or("");
        assert!(
            err.contains("soundness guard") && err.contains(label),
            "expected soundness guard error naming `{label}`, got: {err}"
        );
        assert_eq!(
            fs::read_to_string(&lean_file).unwrap(),
            orig,
            "{label} edit must be rolled back byte-for-byte"
        );
    }

    if !elan_lean_available() {
        return;
    }

    // 2. Comments (`-- sorry`, `/- admit -/`) and strings (`"axiom"`) pass soundness AND
    //    real Lean 4 kernel verification even with `~/.elan/bin` omitted from `PATH`.
    let benign_src = concat!(
        "-- sorry admit axiom in a line comment\n",
        "/- block comment mentioning sorry /- nested admit -/ axiom -/\n",
        "def note : String := \"sorry admit axiom\"\n",
        "theorem add_zero_ok (n : Nat) : n + 0 = n := by\n",
        "  omega\n",
    );
    write_replace_edit(
        &edits_path,
        "demo",
        "lean/Proof.lean",
        0,
        orig.len(),
        benign_src,
    );
    let ok = exec_vein_with_path(
        &[
            "--json",
            "--apply-edits",
            edits_arg,
            "--verify-lake",
            repo_arg,
        ],
        Some(&stripped_path),
    );
    assert!(
        ok.status.success(),
        "benign Lean edit should pass --verify-lake via elan fallback:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );
    let ok_json = parse_json(&ok);
    assert_eq!(ok_json["status"], "applied", "{ok_json}");
    assert_eq!(ok_json["verified"], true, "{ok_json}");
    assert_eq!(fs::read_to_string(&lean_file).unwrap(), benign_src);

    // 3. A real Lean kernel type error fails verification with Lean's diagnostic and rolls back.
    let type_err_src = "theorem broken : 1 = 2 := by rfl\n";
    write_replace_edit(
        &edits_path,
        "demo",
        "lean/Proof.lean",
        0,
        benign_src.len(),
        type_err_src,
    );
    let bad = exec_vein_with_path(
        &[
            "--json",
            "--apply-edits",
            edits_arg,
            "--verify-lake",
            repo_arg,
        ],
        Some(&stripped_path),
    );
    assert!(!bad.status.success());
    let bad_json = parse_json(&bad);
    assert_eq!(bad_json["status"], "rolled-back", "{bad_json}");
    let bad_err = bad_json["error"].as_str().unwrap_or("");
    assert!(
        bad_err.contains("rfl") || bad_err.contains("error"),
        "expected Lean diagnostic captured from stdout, got: {bad_err}"
    );
    assert_eq!(fs::read_to_string(&lean_file).unwrap(), benign_src);
}

#[test]
fn extract_lean_verify_lake_and_verify_auto_work_without_lakefile_or_elan_on_path() {
    if !elan_lean_available() {
        return;
    }

    let alpha_src = concat!(
        "def scoreAlpha (xs : List Int) (bias : Int) : Int :=\n",
        "  let acc := xs.foldl (fun s x => if x > 10 then s + x * 2 else s - 1) bias\n",
        "  if acc > 0 then acc else bias\n",
    );
    let beta_src = concat!(
        "def scoreBeta (entries : List Int) (offset : Int) : Int :=\n",
        "  let total := entries.foldl (λ t y => if y > 10 then t + y * 2 else t - 1) offset\n",
        "  if total > 0 then total else offset\n",
    );
    let stripped_path = path_without_elan();

    // Test both `--verify-lake` and `--verify-auto` on a standalone Lean repo with NO lakefile
    // and with `~/.elan/bin` omitted from `PATH`.
    for verify_flag in ["--verify-lake", "--verify-auto"] {
        let root = ScratchDir::new(&format!(
            "standalone-{}",
            verify_flag.trim_start_matches('-')
        ));
        root.put("lean/Alpha.lean", alpha_src);
        root.put("lean/Beta.lean", beta_src);
        let repo_arg = root.0.to_str().unwrap();

        let out = exec_vein_with_path(
            &[
                "--json",
                "--min-tokens",
                "10",
                "--extract-lean",
                "lean/Shared.lean",
                "--apply",
                verify_flag,
                repo_arg,
            ],
            Some(&stripped_path),
        );
        assert!(
            out.status.success(),
            "vein --extract-lean {verify_flag} failed without lakefile/PATH elan:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let json = parse_json(&out);
        let outcomes = json["outcomes"].as_array().unwrap();
        assert_eq!(outcomes.len(), 1, "{json}");
        assert_eq!(outcomes[0]["status"], "applied", "{json}");
        assert_eq!(outcomes[0]["verified"], true, "{json}");
        assert!(root.0.join("lean/Shared.lean").is_file());
        // Ensure temporary `.olean` artifacts did not pollute the repository.
        assert!(!root.0.join("lean/Shared.olean").exists());
        assert!(!root.0.join("Shared.olean").exists());
    }
}

#[test]
fn generate_lean_proofs_workflow_has_five_stages_and_passes_lattice_import_check() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let workflow_path = manifest_dir.join("../../workflows/generate-lean-proofs.ncl");
    assert!(
        workflow_path.is_file(),
        "missing workflow file: {}",
        workflow_path.display()
    );

    let text = fs::read_to_string(&workflow_path).unwrap();
    for stage in [
        "schema-drift-gate",
        "algo-equiv-lean-synth",
        "lean-elab-dump",
        "lean-proof-extract-verify",
        "verified-fleet-index-publish",
    ] {
        assert!(
            text.contains(stage),
            "workflow must declare stage `{stage}`"
        );
    }

    let lattice_bin = find_lattice_bin();
    let Some(lattice) = lattice_bin else {
        return;
    };

    let scratch = ScratchDir::new("wave14-lattice-import");
    let out = Command::new(&lattice)
        .arg("--data-dir")
        .arg(&scratch.0)
        .arg("import")
        .arg(&workflow_path)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lattice import failed (bin={}):\nstdout: {}\nstderr: {}",
        lattice.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let show = Command::new(&lattice)
        .arg("--data-dir")
        .arg(&scratch.0)
        .args(["workflow", "show", "generate-lean-proofs"])
        .output()
        .unwrap();
    assert!(
        show.status.success(),
        "lattice workflow show failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&show.stdout),
        String::from_utf8_lossy(&show.stderr)
    );
    let stdout = String::from_utf8_lossy(&show.stdout);
    assert!(stdout.contains("workflow_revision: blake3:"), "{stdout}");
    assert!(stdout.contains("name: generate-lean-proofs"), "{stdout}");
    assert!(stdout.contains("nodes: 5"), "{stdout}");
    assert!(stdout.contains("edges: 4"), "{stdout}");
}

#[test]
fn emit_lean_dumper_runs_under_real_lake_and_feeds_vein() {
    let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) else {
        return;
    };
    let lake_bin = PathBuf::from(&home).join(".elan/bin/lake");
    if !lake_bin.is_file() {
        return;
    }

    let tmp = ScratchDir::new("elab-dumper");
    tmp.put(
        "lakefile.lean",
        "import Lake\nopen Lake DSL\n\npackage dumpTest where\n\nlean_lib DumpTest where\n",
    );
    tmp.put(
        "DumpTest/A.lean",
        "theorem add_zero_a (n : Nat) : n + 0 = n := by omega\n",
    );
    tmp.put(
        "DumpTest/B.lean",
        "theorem add_zero_b (m : Nat) : m + 0 = m := by omega\n",
    );

    let dumper_path = tmp.0.join("vein_elab_dump.lean");
    let emit_out = exec_vein_with_path(
        &["--emit-lean-dumper", dumper_path.to_str().unwrap()],
        None,
    );
    assert!(
        emit_out.status.success(),
        "--emit-lean-dumper failed: {}",
        String::from_utf8_lossy(&emit_out.stderr)
    );

    let elan_dir = PathBuf::from(&home).join(".elan/bin");
    let cur_path = env::var_os("PATH").unwrap_or_default();
    let mut dirs = vec![elan_dir];
    dirs.extend(env::split_paths(&cur_path));
    let with_elan = env::join_paths(&dirs).unwrap();

    let build_out = Command::new(&lake_bin)
        .args(["build", "DumpTest.A", "DumpTest.B"])
        .current_dir(&tmp.0)
        .env("PATH", &with_elan)
        .output()
        .unwrap();
    assert!(
        build_out.status.success(),
        "lake build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    let dump_out = Command::new(&lake_bin)
        .args([
            "env",
            "lean",
            "--run",
            dumper_path.to_str().unwrap(),
            "DumpTest.A",
            "DumpTest.B",
        ])
        .current_dir(&tmp.0)
        .env("PATH", &with_elan)
        .output()
        .unwrap();
    assert!(
        dump_out.status.success(),
        "lake env lean --run dumper failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&dump_out.stdout),
        String::from_utf8_lossy(&dump_out.stderr)
    );
    let elab_json: Value = serde_json::from_slice(&dump_out.stdout).expect("valid elab JSON");
    assert_eq!(elab_json["schema_version"], 1);
    let decls = elab_json["decls"].as_array().unwrap();
    assert!(
        decls.iter().any(|d| d["name"] == "add_zero_a")
            && decls.iter().any(|d| d["name"] == "add_zero_b"),
        "expected both theorems in elaborated dump: {elab_json}"
    );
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
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(home).join(".local/bin/lattice");
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}
