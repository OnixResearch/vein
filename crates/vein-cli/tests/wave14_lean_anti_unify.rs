//! End-to-end Wave 14 Lean 4 Anti-Unification & Tier-1 Tactic-Macro Auto-Extraction tests,
//! kernel-verified against real Lean 4.36.0 (`$HOME/.elan/bin/lean` and `$HOME/.elan/bin/lake`).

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
        let dir = std::env::temp_dir().join(format!(
            "vein-w14-lean-au-{tag}-{}-{seq}",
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

fn find_elan_tool(name: &str) -> PathBuf {
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let cand = dir.join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let cand = PathBuf::from(home).join(".elan/bin").join(name);
        if cand.is_file() {
            return cand;
        }
    }
    panic!("required Lean 4 toolchain binary `{name}` not found in PATH or $HOME/.elan/bin");
}

fn exec_vein(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("--no-cache")
        .args(args)
        .output()
        .unwrap()
}

fn parse_stdout_json(out: &std::process::Output) -> Value {
    assert!(
        out.status.success(),
        "vein failed (status={}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    serde_json::from_slice(&out.stdout).expect("valid JSON stdout")
}

/// Compile `shared_rel` (under `root/lean/`) to `.olean` and typecheck every consumer file
/// under `root/lean/` using real Lean 4, asserting zero errors and zero `sorry`/`admit`/`axiom`.
fn verify_lean_modules_with_kernel(root: &Path, shared_rel: &str, consumer_rels: &[&str]) {
    let lean = find_elan_tool("lean");
    let lean_dir = root.join("lean");
    let shared_path = root.join(shared_rel);
    let shared_src = fs::read_to_string(&shared_path).expect("shared lean file exists");
    assert_no_unsound_tokens(&shared_src, shared_rel);

    let olean_path = shared_path.with_extension("olean");
    let shared_out = Command::new(&lean)
        .arg("-o")
        .arg(&olean_path)
        .arg(&shared_path)
        .current_dir(&lean_dir)
        .env("LEAN_PATH", &lean_dir)
        .output()
        .expect("spawn lean on shared module");
    assert!(
        shared_out.status.success(),
        "Lean kernel rejected `{shared_rel}`:\n--- source ---\n{shared_src}\n--- stdout ---\n{}\n--- stderr ---\n{}",
        String::from_utf8_lossy(&shared_out.stdout),
        String::from_utf8_lossy(&shared_out.stderr),
    );

    for rel in consumer_rels {
        let path = root.join(rel);
        let src = fs::read_to_string(&path).expect("consumer lean file exists");
        assert_no_unsound_tokens(&src, rel);
        let out = Command::new(&lean)
            .arg(&path)
            .current_dir(&lean_dir)
            .env("LEAN_PATH", &lean_dir)
            .output()
            .expect("spawn lean on consumer");
        assert!(
            out.status.success(),
            "Lean kernel rejected consumer `{rel}`:\n--- source ---\n{src}\n--- shared ---\n{shared_src}\n--- stdout ---\n{}\n--- stderr ---\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

fn assert_no_unsound_tokens(src: &str, label: &str) {
    for line in src.lines() {
        let code = line.split("--").next().unwrap_or("");
        for word in code.split(|c: char| !c.is_alphanumeric() && c != '_') {
            assert!(
                !matches!(word, "sorry" | "admit" | "axiom"),
                "unsound token `{word}` found in `{label}`:\n{src}"
            );
        }
    }
}

#[test]
fn lean_anti_unify_cross_file_theorems_and_verify_with_lean4_kernel() {
    let root = ScratchDir::new("cross-theorems");
    root.put(
        "lean/Alpha.lean",
        concat!(
            "theorem add_five (n : Nat) : n + 5 = 5 + n := by\n",
            "  have h : 5 + n = n + 5 := Nat.add_comm 5 n\n",
            "  exact h.symm\n\n",
            "namespace Metrics\n",
            "theorem bound_ten (n : Nat) (h : n ≤ 10) : n ≤ 10 + 1 := by\n",
            "  have h1 : n ≤ 10 := h\n",
            "  omega\n",
            "end Metrics\n",
        ),
    );
    root.put(
        "lean/Beta.lean",
        concat!(
            "theorem add_twenty (m : Nat) : m + 20 = 20 + m := by\n",
            "  have k : 20 + m = m + 20 := Nat.add_comm 20 m\n",
            "  exact k.symm\n\n",
            "namespace Limits\n",
            "theorem bound_fifty (m : Nat) (k : m ≤ 50) : m ≤ 50 + 1 := by\n",
            "  have k1 : m ≤ 50 := k\n",
            "  omega\n",
            "end Limits\n",
        ),
    );

    let repo_arg = root.0.to_str().unwrap();
    let applied = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "8",
        "--extract-lean",
        "lean/Shared.lean",
        "--parameterize",
        "--apply",
        repo_arg,
    ]));

    let actions = applied["plan"]["actions"].as_array().unwrap();
    assert_eq!(actions.len(), 1, "{applied}");
    assert_eq!(actions[0]["kind"], "lean-parameterized-extract");
    assert_eq!(applied["outcomes"][0]["status"], "applied", "{applied}");

    let shared = fs::read_to_string(root.0.join("lean/Shared.lean")).unwrap();
    assert!(shared.contains("namespace VeinShared"), "{shared}");
    assert!(
        shared.contains("theorem add_five_gen (p0 : Nat) (n : Nat) : n + p0 = p0 + n := by"),
        "{shared}"
    );
    assert!(
        shared
            .contains("theorem bound_ten_gen (p0 : Nat) (n : Nat) (h : n ≤ p0) : n ≤ p0 + 1 := by"),
        "{shared}"
    );

    let beta = fs::read_to_string(root.0.join("lean/Beta.lean")).unwrap();
    assert!(beta.starts_with("import Shared\n"), "{beta}");
    assert!(beta.contains(":= VeinShared.add_five_gen 20 m"), "{beta}");
    assert!(
        beta.contains(":= _root_.VeinShared.bound_ten_gen 50 m k"),
        "{beta}"
    );

    verify_lean_modules_with_kernel(
        &root.0,
        "lean/Shared.lean",
        &["lean/Alpha.lean", "lean/Beta.lean"],
    );
}

#[test]
fn lean_anti_unify_same_file_string_bool_nat_and_verify_with_lean4_kernel() {
    let root = ScratchDir::new("same-file-multi-lit");
    root.put(
        "lean/Format.lean",
        concat!(
            "def labelAlpha (x : String) (n : Nat) : String :=\n",
            "  if true then \"alpha:\" ++ x ++ toString (n + 5) else x\n\n",
            "def labelBeta (y : String) (m : Nat) : String :=\n",
            "  if false then \"beta:\" ++ y ++ toString (m + 9) else y\n",
        ),
    );

    let repo_arg = root.0.to_str().unwrap();
    let applied = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "8",
        "--extract-lean",
        "lean/Shared.lean",
        "--parameterize",
        "--apply",
        repo_arg,
    ]));

    let actions = applied["plan"]["actions"].as_array().unwrap();
    assert_eq!(actions.len(), 1, "{applied}");
    assert_eq!(actions[0]["kind"], "lean-parameterized-extract");
    assert_eq!(applied["outcomes"][0]["status"], "applied", "{applied}");

    let shared = fs::read_to_string(root.0.join("lean/Shared.lean")).unwrap();
    assert!(
        shared.contains(
            "def labelAlpha_gen (p0 : Bool) (p1 : String) (p2 : Nat) (x : String) (n : Nat) : String :="
        ),
        "{shared}"
    );
    let fmt = fs::read_to_string(root.0.join("lean/Format.lean")).unwrap();
    assert!(fmt.starts_with("import Shared\n"), "{fmt}");
    assert!(
        fmt.contains(":= VeinShared.labelAlpha_gen true \"alpha:\" 5 x n"),
        "{fmt}"
    );
    assert!(
        fmt.contains(":= VeinShared.labelAlpha_gen false \"beta:\" 9 y m"),
        "{fmt}"
    );

    verify_lean_modules_with_kernel(&root.0, "lean/Shared.lean", &["lean/Format.lean"]);
}

#[test]
fn lean_tier1_tactic_macro_extract_and_verify_with_lean4_kernel() {
    let root = ScratchDir::new("tactic-macro");
    root.put(
        "lean/ProofA.lean",
        concat!(
            "theorem arithA (a b : Nat) (h : a ≤ b) : a + 0 ≤ b + 1 := by\n",
            "  simp [Nat.add_zero]\n",
            "  omega\n\n",
            "theorem symmA (a b : Nat) : a = b → b + 0 = a := by\n",
            "  intro h\n",
            "  simp [Nat.add_zero]\n",
            "  omega\n",
        ),
    );
    root.put(
        "lean/ProofB.lean",
        concat!(
            "theorem arithB (x y z : Nat) (k : x ≤ y) : x + 0 + z ≤ y + z + 2 := by\n",
            "  simp [Nat.add_zero]\n",
            "  omega\n\n",
            "theorem symmB (u v w : Nat) : u + w = v + w → v + 0 = u := by\n",
            "  intro h\n",
            "  simp [Nat.add_zero]\n",
            "  omega\n",
        ),
    );

    let repo_arg = root.0.to_str().unwrap();
    let applied = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Shared.lean",
        "--apply",
        repo_arg,
    ]));

    let actions = applied["plan"]["actions"].as_array().unwrap();
    assert_eq!(actions.len(), 1, "{applied}");
    assert_eq!(actions[0]["kind"], "lean-tactic-macro-extract");
    assert_eq!(applied["outcomes"][0]["status"], "applied", "{applied}");

    let shared = fs::read_to_string(root.0.join("lean/Shared.lean")).unwrap();
    assert!(
        shared.contains("macro \"vein_tactic_aritha\" : tactic => `(tactic| ("),
        "{shared}"
    );
    assert!(
        shared.contains("macro \"vein_tactic_symma\" : tactic => `(tactic| ("),
        "{shared}"
    );

    let proof_a = fs::read_to_string(root.0.join("lean/ProofA.lean")).unwrap();
    assert!(proof_a.starts_with("import Shared\n"), "{proof_a}");
    assert!(proof_a.contains(":= by vein_tactic_aritha"), "{proof_a}");
    assert!(proof_a.contains(":= by vein_tactic_symma"), "{proof_a}");

    verify_lean_modules_with_kernel(
        &root.0,
        "lean/Shared.lean",
        &["lean/ProofA.lean", "lean/ProofB.lean"],
    );
}

#[test]
fn lean_anti_unify_and_tactic_macro_fail_closed_cases() {
    let root = ScratchDir::new("fail-closed");
    root.put(
        "lean/PatA.lean",
        concat!(
            "def matchA (n : Nat) : Nat :=\n",
            "  match n with\n",
            "  | 5 => n + 10\n",
            "  | _ => n + 1\n\n",
            "theorem alphaProofA (a b : Nat) : a = b → b = a := by\n",
            "  intro h\n",
            "  simp [Nat.add_zero]\n",
            "  omega\n\n",
            "theorem paramRefA (n : Nat) : n + 0 = n := by\n",
            "  cases n\n",
            "  · rfl\n",
            "  · simp [Nat.add_zero]\n",
        ),
    );
    root.put(
        "lean/PatB.lean",
        concat!(
            "def matchB (m : Nat) : Nat :=\n",
            "  match m with\n",
            "  | 9 => m + 10\n",
            "  | _ => m + 1\n\n",
            "theorem alphaProofB (x y z : Nat) : x + z = y + z → y = x := by\n",
            "  intro k\n",
            "  simp [Nat.add_zero]\n",
            "  omega\n\n",
            "theorem paramRefB (n : Nat) : n + 0 + 0 = n := by\n",
            "  cases n\n",
            "  · rfl\n",
            "  · simp [Nat.add_zero]\n",
        ),
    );

    let repo_arg = root.0.to_str().unwrap();
    let dry = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Shared.lean",
        "--parameterize",
        repo_arg,
    ]));

    let actions = dry["plan"]["actions"].as_array().unwrap();
    assert!(
        actions.is_empty(),
        "pattern literal, alpha-renamed proof, and param-ref proof must all fail closed: {dry}"
    );
    let manuals = dry["plan"]["manual_plans"].as_array().unwrap();
    assert!(
        manuals.len() >= 3,
        "expected fail-closed manual plans for all 3 groups: {dry}"
    );

    // Also test `--max-params 1` failing closed on a 2-hole pair.
    let maxp_root = ScratchDir::new("max-params");
    maxp_root.put(
        "lean/M1.lean",
        "theorem m1 (n : Nat) : n + 1 + 2 = 2 + 1 + n := by\n  have h : 1 + 2 = 3 := rfl\n  omega\n",
    );
    maxp_root.put(
        "lean/M2.lean",
        "theorem m2 (k : Nat) : k + 4 + 5 = 5 + 4 + k := by\n  have j : 4 + 5 = 9 := rfl\n  omega\n",
    );
    let maxp_dry = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Shared.lean",
        "--parameterize",
        "--max-params",
        "1",
        maxp_root.0.to_str().unwrap(),
    ]));
    assert!(
        maxp_dry["plan"]["actions"].as_array().unwrap().is_empty(),
        "exceeding --max-params 1 must fail closed: {maxp_dry}"
    );
    assert!(
        !maxp_dry["plan"]["manual_plans"]
            .as_array()
            .unwrap()
            .is_empty(),
        "expected manual plan for exceeded max-params: {maxp_dry}"
    );
}

#[test]
fn combined_lake_project_shared_parameterized_and_tactic_macro_verified_by_lake_build() {
    let lake = find_elan_tool("lake");
    let root = ScratchDir::new("lake-combined");
    root.put(
        "lakefile.toml",
        concat!(
            "name = \"vein_demo\"\n",
            "version = \"0.1.0\"\n",
            "defaultTargets = [\"Demo\"]\n\n",
            "[[lean_lib]]\n",
            "name = \"Demo\"\n",
            "srcDir = \"lean\"\n",
        ),
    );
    root.put("lean/Demo.lean", "import Demo.ModA\nimport Demo.ModB\n");
    root.put(
        "lean/Demo/ModA.lean",
        concat!(
            "def scoreA (xs : List Int) (bias : Int) : Int :=\n",
            "  let acc := xs.foldl (fun s x => if x > 10 then s + x * 2 else s - 1) bias\n",
            "  if acc > 0 then acc else bias\n\n",
            "theorem add_five (n : Nat) : n + 5 = 5 + n := by\n",
            "  have h : 5 + n = n + 5 := Nat.add_comm 5 n\n",
            "  exact h.symm\n\n",
            "theorem arithA (a b : Nat) (h : a ≤ b) : a + 0 ≤ b + 1 := by\n",
            "  simp [Nat.add_zero]\n",
            "  omega\n",
        ),
    );
    root.put(
        "lean/Demo/ModB.lean",
        concat!(
            "def scoreB (entries : List Int) (offset : Int) : Int :=\n",
            "  let tot := entries.foldl (fun t y => if y > 10 then t + y * 2 else t - 1) offset\n",
            "  if tot > 0 then tot else offset\n\n",
            "theorem add_twelve (m : Nat) : m + 12 = 12 + m := by\n",
            "  have k : 12 + m = m + 12 := Nat.add_comm 12 m\n",
            "  exact k.symm\n\n",
            "theorem arithB (x y z : Nat) (k : x ≤ y) : x + 0 + z ≤ y + z + 2 := by\n",
            "  simp [Nat.add_zero]\n",
            "  omega\n",
        ),
    );

    let repo_arg = root.0.to_str().unwrap();
    let verify_cmd = format!("{} build", lake.display());
    let applied = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Demo/Shared.lean",
        "--parameterize",
        "--apply",
        "--verify-cmd",
        &verify_cmd,
        repo_arg,
    ]));

    let outcomes = applied["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 3, "{applied}");
    for outcome in outcomes {
        assert_eq!(outcome["status"], "applied", "{applied}");
        assert_eq!(outcome["verified"], true, "{applied}");
    }

    let shared = fs::read_to_string(root.0.join("lean/Demo/Shared.lean")).unwrap();
    assert_no_unsound_tokens(&shared, "lean/Demo/Shared.lean");
    assert!(shared.contains("def scoreA"), "{shared}");
    assert!(shared.contains("theorem add_five_gen"), "{shared}");
    assert!(shared.contains("macro \"vein_tactic_aritha\""), "{shared}");
}
