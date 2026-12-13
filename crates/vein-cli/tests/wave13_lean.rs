//! End-to-end Wave 13 Lean 4 CLI tests:
//! - `--extract-lean` dry-run, `--apply` + verify + rollback, and `--verify` refusal
//! - `--build-fleet-index --lang lean` and `--fleet-index --lang lean`
//! - `--check-schema-drift` for Rust `struct`+`enum` <-> Lean `structure`+`inductive`
//! - `--emit-lean-dumper` and `--lean-elab-json`
//! - `--lang lean --blocks --explain-diffs`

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
        let dir =
            std::env::temp_dir().join(format!("vein-w13-lean-{tag}-{}-{seq}", std::process::id()));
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

#[test]
fn extract_lean_dry_run_apply_rollback_and_cargo_verify_refusal() {
    let root = ScratchDir::new("extract");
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
    let alpha_path = root.put("lean/Alpha.lean", alpha_src);
    let beta_path = root.put("lean/Beta.lean", beta_src);
    let repo_arg = root.0.to_str().unwrap();

    // 1. Dry-run emits LeanSharedExtract action without touching disk.
    let dry = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "10",
        "--extract-lean",
        "lean/Shared.lean",
        repo_arg,
    ]));
    assert_eq!(dry["mode"], "dry-run");
    let actions = dry["plan"]["actions"].as_array().unwrap();
    assert_eq!(actions.len(), 1, "{dry}");
    assert_eq!(actions[0]["kind"], "lean-shared-extract");
    assert!(!root.0.join("lean/Shared.lean").exists());

    // 2. `--verify` (cargo check) is refused before modifying a Lean-only repo.
    let refused = exec_vein(&[
        "--min-tokens",
        "10",
        "--extract-lean",
        "lean/Shared.lean",
        "--apply",
        "--verify",
        repo_arg,
    ]);
    assert!(!refused.status.success());
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(stderr.contains("--verify-lake"), "{stderr}");
    assert!(!root.0.join("lean/Shared.lean").exists());

    // 3. Failing `--verify-cmd false` rolls back all edits cleanly.
    let rolled = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "10",
        "--extract-lean",
        "lean/Shared.lean",
        "--apply",
        "--verify-cmd",
        "false",
        repo_arg,
    ]));
    assert_eq!(rolled["outcomes"][0]["status"], "rolled-back", "{rolled}");
    assert!(!root.0.join("lean/Shared.lean").exists());
    assert_eq!(fs::read_to_string(&alpha_path).unwrap(), alpha_src);
    assert_eq!(fs::read_to_string(&beta_path).unwrap(), beta_src);

    // 4. Passing `--verify-cmd true` writes shared module and rewrites both files.
    let applied = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "10",
        "--extract-lean",
        "lean/Shared.lean",
        "--apply",
        "--verify-cmd",
        "true",
        repo_arg,
    ]));
    assert_eq!(applied["outcomes"][0]["status"], "applied", "{applied}");
    assert_eq!(applied["outcomes"][0]["verified"], true, "{applied}");
    let shared = fs::read_to_string(root.0.join("lean/Shared.lean")).unwrap();
    assert!(shared.contains("namespace VeinShared"), "{shared}");
    assert!(shared.contains("def scoreAlpha"), "{shared}");
    let beta_after = fs::read_to_string(&beta_path).unwrap();
    assert!(beta_after.starts_with("import Shared\n"), "{beta_after}");
    assert!(
        beta_after.contains(":= VeinShared.scoreAlpha entries offset"),
        "{beta_after}"
    );
}

#[test]
fn lean_fleet_index_build_and_check_round_trip() {
    let root = ScratchDir::new("fleet-index");
    let leaf_dir = root.0.join("vstd-leaf");
    let app_dir = root.0.join("consumer-app");
    fs::create_dir_all(leaf_dir.join("lean")).unwrap();
    fs::create_dir_all(app_dir.join("lean")).unwrap();
    fs::write(
        leaf_dir.join("lean/Seq.lean"),
        concat!(
            "def clampSum (xs : List Int) (limit : Int) : Int :=\n",
            "  let acc := xs.foldl (fun s x => if x > limit then s + limit else s + x) 0\n",
            "  if acc > 0 then acc else limit\n",
        ),
    )
    .unwrap();
    fs::write(
        app_dir.join("lean/App.lean"),
        concat!(
            "def boundTotal (items : List Int) (cap : Int) : Int :=\n",
            "  let sum := items.foldl (fun t y => if y > cap then t + cap else t + y) 0\n",
            "  if sum > 0 then sum else cap\n",
        ),
    )
    .unwrap();

    let idx_path = root.0.join("lean-fleet.json");
    let built = exec_vein(&[
        "--lang",
        "lean",
        "--min-tokens",
        "10",
        "--build-fleet-index",
        idx_path.to_str().unwrap(),
        leaf_dir.to_str().unwrap(),
    ]);
    assert!(
        built.status.success(),
        "build-fleet-index failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    assert!(idx_path.is_file());

    let checked = parse_stdout_json(&exec_vein(&[
        "--json",
        "--lang",
        "lean",
        "--min-tokens",
        "10",
        "--fleet-index",
        idx_path.to_str().unwrap(),
        app_dir.to_str().unwrap(),
    ]));
    assert!(
        checked["diagnostic_count"].as_u64().unwrap_or(0) >= 1,
        "expected Lean fleet index hit: {checked}"
    );
}

#[test]
fn check_schema_drift_aligns_rust_and_lean_records_and_adts() {
    let root = ScratchDir::new("schema-drift");
    root.put(
        "crates/backend/src/ir.rs",
        concat!(
            "pub struct NodeMeta {\n",
            "    pub id: u64,\n",
            "    pub namespace: String,\n",
            "    pub span_start: u32,\n",
            "    pub span_end: u32,\n",
            "}\n\n",
            "pub enum ExprOp {\n",
            "    Add,\n",
            "    Sub,\n",
            "    Mul,\n",
            "    Xor,\n",
            "}\n",
        ),
    );
    root.put(
        "lean/Ir.lean",
        concat!(
            "structure NodeMeta where\n",
            "  id : Nat\n",
            "  «namespace» : String\n",
            "  spanStart : Nat\n",
            "  spanEnd : Nat\n",
            "  extraTag : String\n\n",
            "inductive ExprOp where\n",
            "  | add\n",
            "  | sub\n",
            "  | mul\n",
            "  | div\n",
        ),
    );
    let report = parse_stdout_json(&exec_vein(&[
        "--json",
        "--check-schema-drift",
        root.0.to_str().unwrap(),
    ]));
    let groups = report["report"]["groups"].as_array().unwrap();
    let has_record_drift = groups
        .iter()
        .any(|g| g["kind"] == "record" && g["alignment"] == "drifted");
    let has_enum_drift = groups
        .iter()
        .any(|g| g["kind"] == "enum" && g["alignment"] == "drifted");
    assert!(has_record_drift, "expected Record drift group: {report}");
    assert!(has_enum_drift, "expected Enum/ADT drift group: {report}");
}

#[test]
fn emit_lean_dumper_and_ingest_elaborated_lean_json() {
    let root = ScratchDir::new("elab-json");
    let dumper_path = root.0.join("scripts/DumpElab.lean");
    let emit_out = exec_vein(&["--emit-lean-dumper", dumper_path.to_str().unwrap()]);
    assert!(
        emit_out.status.success(),
        "emit-lean-dumper failed: {}",
        String::from_utf8_lossy(&emit_out.stderr)
    );
    let script = fs::read_to_string(&dumper_path).unwrap();
    assert!(script.contains("exprToSexp"), "{script}");
    assert!(script.contains("import Lean"), "{script}");

    let expr_sexp = "(lam Nat (lam Nat (app (app Nat.add #1) (app (app Nat.mul #0) (nat 2)))))";
    let type_sexp = "(forall Nat (forall Nat Nat))";
    let elab_json = serde_json::json!({
        "schema_version": 1,
        "decls": [
            {
                "name": "ModA.compute",
                "kind": "def",
                "path": "ModA.lean",
                "start_line": 1,
                "end_line": 5,
                "type_expr": type_sexp,
                "value_expr": expr_sexp,
                "is_private": false,
                "is_test": false
            },
            {
                "name": "ModB.evaluate",
                "kind": "def",
                "path": "ModB.lean",
                "start_line": 1,
                "end_line": 5,
                "type_expr": type_sexp,
                "value_expr": expr_sexp,
                "is_private": false,
                "is_test": false
            }
        ]
    });
    let json_path = root.put("elab.json", &elab_json.to_string());
    let report = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--lean-elab-json",
        json_path.to_str().unwrap(),
    ]));
    let matches = report["matches"].as_array().unwrap();
    assert!(
        !matches.is_empty(),
        "expected elaborated Lean clone match: {report}"
    );
}

#[test]
fn lean_blocks_and_explain_diffs_cli_smoke() {
    let root = ScratchDir::new("blocks-diff");
    root.put(
        "lean/ProofA.lean",
        concat!(
            "theorem lemmaA (a b c : Nat) (h : a ≤ b) : a + c ≤ b + c := by\n",
            "  have h1 : a + 0 ≤ b + 0 := by\n",
            "    intro k\n",
            "    simp [Nat.add_zero]\n",
            "    omega\n",
            "  omega\n",
        ),
    );
    root.put(
        "lean/ProofB.lean",
        concat!(
            "theorem lemmaB (x y z : Nat) (h : x ≤ y) : x + z ≤ y + z := by\n",
            "  have k1 : x + 0 ≤ y + 0 := by\n",
            "    intro m\n",
            "    rw [Nat.add_zero]\n",
            "    omega\n",
            "  omega\n",
        ),
    );
    let out = exec_vein(&[
        "--lang",
        "lean",
        "--blocks",
        "--explain-diffs",
        "--min-tokens",
        "6",
        root.0.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "lean blocks+explain-diffs failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("lean"), "{stdout}");
    assert!(Path::new(root.0.join("lean/ProofA.lean").to_str().unwrap()).is_file());
}

#[test]
fn verus_macro_body_extraction_and_spec_body_split_cli() {
    let root = ScratchDir::new("verus-macro");
    root.put(
        "src/a.rs",
        concat!(
            "verus! {\n",
            "pub open spec fn scaled(n: int, pct: int) -> int {\n",
            "    (n * pct) / 100\n",
            "}\n",
            "pub fn compute_a(cap: u32, pct: u32) -> (out: u32)\n",
            "    requires\n",
            "        pct <= 100,\n",
            "    ensures\n",
            "        out as int == scaled(cap as int, pct as int),\n",
            "        out <= cap,\n",
            "{\n",
            "    ((cap as u64 * pct as u64) / 100u64) as u32\n",
            "}\n",
            "}\n",
        ),
    );
    root.put(
        "src/b.rs",
        concat!(
            "verus! {\n",
            "pub open spec fn scaled_b(x: int, p: int) -> int {\n",
            "    (x * p) / 100\n",
            "}\n",
            "pub fn compute_b(limit: u32, share: u32) -> (res: u32)\n",
            "    requires\n",
            "        share <= 100,\n",
            "    ensures\n",
            "        res as int == scaled_b(limit as int, share as int),\n",
            "        res <= limit,\n",
            "{\n",
            "    ((limit as u64 * share as u64) / 100u64) as u32\n",
            "}\n",
            "}\n",
        ),
    );

    let report = parse_stdout_json(&exec_vein(&[
        "--json",
        "--no-cache",
        "--min-tokens",
        "4",
        root.0.to_str().unwrap(),
    ]));
    let units = report["units_indexed"].as_u64().unwrap();
    assert!(
        units >= 6,
        "expected Verus spec/exec/#spec/#body units, got {units}: {report}"
    );
    let matches = report["matches"].as_array().unwrap();
    let clusters = report["clusters"].as_array().unwrap();
    assert!(
        matches.iter().any(|m| {
            m["left"]["symbol"]
                .as_str()
                .is_some_and(|n| n.ends_with("#body"))
                || m["right"]["symbol"]
                    .as_str()
                    .is_some_and(|n| n.ends_with("#body"))
        }),
        "expected Verus #body match in CLI report: {report}"
    );
    assert!(
        clusters.iter().any(|c| {
            c["members"].as_array().is_some_and(|ms| {
                ms.iter()
                    .any(|u| u["symbol"].as_str().is_some_and(|s| s.ends_with("#spec")))
            })
        }),
        "expected Verus #spec cluster in CLI report: {report}"
    );
}

#[test]
fn verus_spec_fn_aligns_with_lean_def_in_schema_drift_cli() {
    let root = ScratchDir::new("verus-lean-drift");
    root.put(
        "verification/spec.rs",
        concat!(
            "verus! {\n",
            "pub open spec fn proportion_entries_spec(capacity: int, proportion: int) -> int {\n",
            "    (capacity * proportion) / 100\n",
            "}\n",
            "}\n",
        ),
    );
    root.put(
        "verification/Specs.lean",
        "def bounds_proofs.proportion_entries_spec (capacity : Int) (proportion : Int) : Int :=\n  (capacity * proportion) / 100\n",
    );

    let report = parse_stdout_json(&exec_vein(&[
        "--json",
        "--no-cache",
        "--check-schema-drift",
        root.0.to_str().unwrap(),
    ]));
    let groups = report["report"]["groups"].as_array().unwrap();
    assert!(
        groups.iter().any(|g| {
            g["kind"] == "spec-fn"
                && g["schema_name"] == "proportion_entries_spec"
                && g["alignment"] == "aligned"
        }),
        "expected aligned Verus<->Lean spec-fn group: {report}"
    );
}

#[test]
fn algo_equiv_emits_vermilion_proof_harness_for_pure_scalar_pair() {
    let root = ScratchDir::new("algo-equiv-vermilion");
    root.put(
        "src/lib.rs",
        concat!(
            "pub fn sum_scaled_a(a: i64, b: i64, c: i64) -> i64 {\n",
            "    let step = a + b;\n",
            "    let scale = c + 1;\n",
            "    step * scale\n",
            "}\n",
            "\n",
            "pub fn sum_scaled_b(x: i64, y: i64, z: i64) -> i64 {\n",
            "    let scale = 1 + z;\n",
            "    let step = y + x;\n",
            "    scale * step\n",
            "}\n",
        ),
    );

    let report = parse_stdout_json(&exec_vein(&[
        "--json",
        "--no-cache",
        "--find-algo-equiv",
        "--min-tokens",
        "4",
        root.0.to_str().unwrap(),
    ]));
    let matches = report["matches"].as_array().unwrap();
    assert!(
        !matches.is_empty(),
        "expected algorithmic equivalence match: {report}"
    );
    let proof = matches[0]["vermilion_proof"]
        .as_str()
        .expect("expected synthesized vermilion_proof harness");
    assert!(proof.contains("verus! {"), "{proof}");
    assert!(proof.contains("proof fn vein_equiv_proof("), "{proof}");
    assert!(proof.contains("ensures"), "{proof}");
}
