//! End-to-end Wave 16 fleet verified theorem retrieval & closed-loop Lean 4 goal-synthesis tests:
//! - Building a real `verified-fleet-index.json` across `proofs/VeinAcyclicity.lean` + a scratch
//!   Lean corpus containing `namespace VeinShared` lemmas, a `vein_tactic_*` proof, and a `sorry` draft
//! - Querying `vein mcp` (`vein_find_similar` with `unit_filter: "statement"`) via `VEIN_FLEET_INDEX`
//!   and verifying `proof_template` + `proof_guidance` (`tactics`, `shared_delegate`, `sound: true/false`)
//! - Exercising `vein --apply-edits <edits.json> --verify-lake` on sound vs unsound `sorry` batches
//!   plus end-to-end `--extract-lean --apply --verify-lake` -> fleet-index republication -> MCP lookup
//! - Validating `workflows/prove-lean-goals.ncl` with `lattice import --check` and verifying it
//!   imports `./shared.ncl` with zero duplicated Nickel bindings.

use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "vein-w16-fleet-proof-loop-{tag}-{}-{seq}",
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

fn describe(out: &Output) -> String {
    format!(
        "status={}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn parse_json(out: &Output) -> Value {
    serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("invalid JSON stdout ({e}):\n{}", describe(out)))
}

fn elan_lean_available() -> bool {
    env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .is_some_and(|p| p.is_file())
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

fn call_mcp_stdio(requests: &[Value], fleet_index_env: Option<&Path>) -> Vec<Value> {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_vein"));
    cmd.arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    match fleet_index_env {
        Some(path) => {
            cmd.env("VEIN_FLEET_INDEX", path);
        }
        None => {
            cmd.env_remove("VEIN_FLEET_INDEX");
        }
    }
    let mut child = cmd.spawn().unwrap();
    {
        let stdin = child.stdin.as_mut().unwrap();
        for req in requests {
            writeln!(stdin, "{req}").unwrap();
        }
    }
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", describe(&out));
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

fn parse_tool_payload(resp: &Value) -> (bool, Value) {
    let result = &resp["result"];
    let is_error = result["isError"].as_bool().unwrap();
    let text = result["content"][0]["text"].as_str().unwrap();
    let payload = serde_json::from_str(text).unwrap_or_else(|_| Value::String(text.to_owned()));
    (is_error, payload)
}

#[test]
fn fleet_index_over_vein_acyclicity_and_shared_corpus_returns_sound_proof_guidance() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let proofs_dir = manifest_dir.join("../../proofs");
    assert!(
        proofs_dir.join("VeinAcyclicity.lean").is_file(),
        "missing proofs/VeinAcyclicity.lean at {}",
        proofs_dir.display()
    );

    let root = ScratchDir::new("fleet-guidance");
    let corpus_dir = root.0.join("lean-corpus");
    root.put(
        "lean-corpus/lean/VeinShared.lean",
        concat!(
            "namespace VeinShared\n",
            "theorem add_zero_shared (x : Nat) : x + 0 = x := by\n",
            "  induction x with\n",
            "  | zero => rfl\n",
            "  | succ k ih =>\n",
            "    simp [Nat.succ_add, ih]\n",
            "    omega\n",
            "end VeinShared\n",
        ),
    );
    root.put(
        "lean-corpus/lean/MacrosAndDrafts.lean",
        concat!(
            "theorem succ_macro_lemma (z : Nat) : z + 1 = Nat.succ z := by\n",
            "  vein_tactic_succ_close\n",
            "\n",
            "theorem mul_one_draft (y : Nat) : y * 1 = y := by\n",
            "  sorry\n",
        ),
    );

    let fleet_path = root.0.join("verified-fleet-index.json");
    let build_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--lang",
            "lean",
            "--min-tokens",
            "6",
            "--build-fleet-index",
            fleet_path.to_str().unwrap(),
            proofs_dir.to_str().unwrap(),
            corpus_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(build_out.status.success(), "{}", describe(&build_out));
    let build_json = parse_json(&build_out);
    assert_eq!(build_json["mode"], "build-fleet-index", "{build_json:#}");
    assert_eq!(build_json["crates"], 2, "{build_json:#}");
    assert!(
        build_json["functions"].as_u64().unwrap() >= 20,
        "expected VeinAcyclicity + scratch corpus units: {build_json:#}"
    );

    // Query `vein mcp` using ONLY `VEIN_FLEET_INDEX` (no `repos` passed!).
    let reqs = vec![
        // 1. Query matching a real theorem from `proofs/VeinAcyclicity.lean` (`Reach.of_sub`).
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": concat!(
                        "theorem goal_reach_mono {Node : Type} {A B : Graph Node}\n",
                        "    (hMono : ∀ p q, A p q → B p q) {p q : Node} (h : Reach A p q) : Reach B p q := by sorry\n"
                    ),
                    "language": "lean",
                    "unit_filter": "statement"
                }
            }
        }),
        // 2. Query matching `namespace VeinShared` lemma -> tactics + shared_delegate + sound: true.
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": "theorem goal_add_zero (n : Nat) : n + 0 = n := by sorry",
                    "language": "lean",
                    "unit_filter": "statement"
                }
            }
        }),
        // 3. Query matching `vein_tactic_*` macro proof -> macro surfaced in tactics + sound: true.
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": "theorem goal_succ (a : Nat) : a + 1 = Nat.succ a := by sorry",
                    "language": "lean",
                    "unit_filter": "statement"
                }
            }
        }),
        // 4. Query matching `sorry` draft -> sound: false so prover agents never copy it.
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": "theorem goal_mul_one (m : Nat) : m * 1 = m := by sorry",
                    "language": "lean",
                    "unit_filter": "statement"
                }
            }
        }),
        // 5. Non-statement query (`unit_filter: "proof"`) omits `proof_guidance` for backwards compat.
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": concat!(
                        "theorem proof_only_goal (m : Nat) : m + 1 = Nat.succ m := by\n",
                        "  induction m with\n",
                        "  | zero => rfl\n",
                        "  | succ j ih =>\n",
                        "    simp [Nat.succ_add, ih]\n",
                        "    omega\n"
                    ),
                    "language": "lean",
                    "unit_filter": "proof",
                    "repos": [corpus_dir.to_str().unwrap()]
                }
            }
        }),
    ];

    let responses = call_mcp_stdio(&reqs, Some(&fleet_path));
    assert_eq!(responses.len(), 5);

    // 1. `proofs/VeinAcyclicity.lean` match via fleet_index alone.
    let (is_err, acyc_res) = parse_tool_payload(&responses[0]);
    assert!(!is_err, "{acyc_res:#}");
    assert!(
        acyc_res["fleet_index_matches"].as_u64().unwrap() >= 1,
        "{acyc_res:#}"
    );
    let acyc_hit = &acyc_res["results"][0];
    assert!(
        acyc_hit["counterpart_symbol"]
            .as_str()
            .unwrap()
            .contains("Reach::of_sub#statement"),
        "{acyc_hit:#}"
    );
    let acyc_tpl = acyc_hit["proof_template"].as_str().unwrap();
    assert!(acyc_tpl.contains("induction h with"), "{acyc_tpl}");
    assert_eq!(
        acyc_hit["proof_guidance"]["tactics"],
        json!(["exact", "induction"]),
        "{acyc_hit:#}"
    );
    assert!(
        acyc_hit["proof_guidance"]["shared_delegate"].is_null(),
        "{acyc_hit:#}"
    );
    assert_eq!(
        acyc_hit["proof_guidance"]["sound"],
        json!(true),
        "{acyc_hit:#}"
    );

    // 2. `VeinShared` match via fleet_index alone.
    let (is_err, shared_res) = parse_tool_payload(&responses[1]);
    assert!(!is_err, "{shared_res:#}");
    assert_eq!(shared_res["fleet_index_matches"], 1, "{shared_res:#}");
    let shared_hit = &shared_res["results"][0];
    assert!(
        shared_hit["proof_template"]
            .as_str()
            .unwrap()
            .contains("theorem add_zero_shared"),
        "{shared_hit:#}"
    );
    assert_eq!(
        shared_hit["proof_guidance"]["tactics"],
        json!(["induction", "omega", "rfl", "simp"]),
        "{shared_hit:#}"
    );
    assert_eq!(
        shared_hit["proof_guidance"]["shared_delegate"],
        json!("VeinShared.add_zero_shared"),
        "{shared_hit:#}"
    );
    assert_eq!(
        shared_hit["proof_guidance"]["sound"],
        json!(true),
        "{shared_hit:#}"
    );

    // 3. `vein_tactic_*` macro match via fleet_index alone.
    let (is_err, macro_res) = parse_tool_payload(&responses[2]);
    assert!(!is_err, "{macro_res:#}");
    assert_eq!(macro_res["fleet_index_matches"], 1, "{macro_res:#}");
    let macro_hit = &macro_res["results"][0];
    assert_eq!(
        macro_hit["proof_guidance"]["tactics"],
        json!(["vein_tactic_succ_close"]),
        "{macro_hit:#}"
    );
    assert_eq!(
        macro_hit["proof_guidance"]["sound"],
        json!(true),
        "{macro_hit:#}"
    );

    // 4. `sorry` draft match -> sound: false.
    let (is_err, draft_res) = parse_tool_payload(&responses[3]);
    assert!(!is_err, "{draft_res:#}");
    assert_eq!(draft_res["fleet_index_matches"], 1, "{draft_res:#}");
    let draft_hit = &draft_res["results"][0];
    assert!(
        draft_hit["proof_template"]
            .as_str()
            .unwrap()
            .contains("sorry"),
        "{draft_hit:#}"
    );
    assert_eq!(
        draft_hit["proof_guidance"]["sound"],
        json!(false),
        "{draft_hit:#}"
    );
    assert_eq!(
        draft_hit["proof_guidance"]["tactics"],
        json!([]),
        "{draft_hit:#}"
    );

    // 5. `#proof` match omits `proof_guidance`.
    let (is_err, proof_res) = parse_tool_payload(&responses[4]);
    assert!(!is_err, "{proof_res:#}");
    assert_eq!(proof_res["result_count"], 1, "{proof_res:#}");
    assert!(
        proof_res["results"][0].get("proof_guidance").is_none(),
        "non-statement matches must omit proof_guidance: {proof_res:#}"
    );
}

#[test]
fn apply_edits_verify_lake_rejects_mixed_sorry_batch_and_accepts_sound_proof_then_republishes() {
    let root = ScratchDir::new("apply-edits-and-republish");
    let repo_dir = root.0.join("target-repo");

    let good_orig = "theorem add_zero_a (n : Nat) : n + 0 = n := by\n  omega\n";
    let bad_orig = "theorem add_zero_b (m : Nat) : m + 0 = m := by\n  omega\n";
    let good_path = root.put("target-repo/lean/Good.lean", good_orig);
    let bad_path = root.put("target-repo/lean/Bad.lean", bad_orig);

    let sound_replacement = concat!(
        "theorem add_zero_a (n : Nat) : n + 0 = n := by\n",
        "  induction n with\n",
        "  | zero => rfl\n",
        "  | succ k ih => simp [Nat.succ_add, ih]\n",
    );
    let sorry_replacement = concat!(
        "theorem add_zero_b (m : Nat) : m + 0 = m := by\n",
        "  sorry\n",
    );

    // 1. Mixed batch containing ONE sound proof and ONE `sorry` proof is rejected atomically
    //    by `--apply-edits --verify-lake`, rolling back BOTH files byte-for-byte.
    let mixed_edits = root.put(
        "mixed-edits.json",
        &serde_json::to_string_pretty(&json!([
            {
                "repo": "target-repo",
                "path": "lean/Good.lean",
                "kind": "replace-span",
                "start_byte": 0,
                "end_byte": good_orig.len(),
                "replacement": sound_replacement,
                "description": "sound candidate proof"
            },
            {
                "repo": "target-repo",
                "path": "lean/Bad.lean",
                "kind": "replace-span",
                "start_byte": 0,
                "end_byte": bad_orig.len(),
                "replacement": sorry_replacement,
                "description": "unsound sorry candidate proof"
            }
        ]))
        .unwrap(),
    );
    let mixed_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--apply-edits",
            mixed_edits.to_str().unwrap(),
            "--verify-lake",
            repo_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !mixed_out.status.success(),
        "mixed batch with sorry must fail --verify-lake: {}",
        describe(&mixed_out)
    );
    let mixed_json = parse_json(&mixed_out);
    assert_eq!(mixed_json["status"], "rolled-back", "{mixed_json:#}");
    let mixed_err = mixed_json["error"].as_str().unwrap_or("");
    assert!(
        mixed_err.contains("soundness guard") && mixed_err.contains("sorry"),
        "expected soundness guard error naming sorry, got: {mixed_err}"
    );
    assert_eq!(fs::read_to_string(&good_path).unwrap(), good_orig);
    assert_eq!(fs::read_to_string(&bad_path).unwrap(), bad_orig);

    if !elan_lean_available() {
        return;
    }

    // 2. Applying the sound candidate edit passes real Lean 4 kernel verification.
    let sound_edits = root.put(
        "sound-edits.json",
        &serde_json::to_string_pretty(&json!([
            {
                "repo": "target-repo",
                "path": "lean/Good.lean",
                "kind": "replace-span",
                "start_byte": 0,
                "end_byte": good_orig.len(),
                "replacement": sound_replacement,
                "description": "sound candidate proof"
            }
        ]))
        .unwrap(),
    );
    let sound_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--apply-edits",
            sound_edits.to_str().unwrap(),
            "--verify-lake",
            repo_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(sound_out.status.success(), "{}", describe(&sound_out));
    let sound_json = parse_json(&sound_out);
    assert_eq!(sound_json["status"], "applied", "{sound_json:#}");
    assert_eq!(sound_json["verified"], true, "{sound_json:#}");
    assert_eq!(fs::read_to_string(&good_path).unwrap(), sound_replacement);

    // 3. Closed-loop Stage 4: align `Bad.lean` to a matching verified proof, hoist into
    //    `lean/VeinShared.lean` with `--extract-lean --apply --verify-lake`, republish
    //    `verified-fleet-index.json`, and retrieve the new `VeinShared.*` delegate via `vein mcp`.
    let twin_proof = concat!(
        "theorem add_zero_b (m : Nat) : m + 0 = m := by\n",
        "  induction m with\n",
        "  | zero => rfl\n",
        "  | succ j ih => simp [Nat.succ_add, ih]\n",
    );
    fs::write(&bad_path, twin_proof).unwrap();

    let extract_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--lang",
            "lean",
            "--min-tokens",
            "6",
            "--blocks",
            "--parameterize",
            "--extract-lean",
            "lean/VeinShared.lean",
            "--apply",
            "--verify-lake",
            repo_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(extract_out.status.success(), "{}", describe(&extract_out));
    let extract_json = parse_json(&extract_out);
    let outcomes = extract_json["outcomes"].as_array().unwrap();
    assert!(!outcomes.is_empty(), "{extract_json:#}");
    assert!(
        outcomes
            .iter()
            .any(|o| o["status"] == "applied" && o["verified"] == true),
        "{extract_json:#}"
    );
    assert!(repo_dir.join("lean/VeinShared.lean").is_file());

    let republished_index = root.0.join("republished-fleet-index.json");
    let repub_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--lang",
            "lean",
            "--min-tokens",
            "6",
            "--build-fleet-index",
            republished_index.to_str().unwrap(),
            repo_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(repub_out.status.success(), "{}", describe(&repub_out));

    let mcp_req = json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": "theorem new_goal (k : Nat) : k + 0 = k := by sorry",
                "language": "lean",
                "unit_filter": "statement",
                "fleet_index": republished_index.to_str().unwrap()
            }
        }
    });
    let resps = call_mcp_stdio(&[mcp_req], None);
    let (is_err, payload) = parse_tool_payload(&resps[0]);
    assert!(!is_err, "{payload:#}");
    assert!(
        payload["result_count"].as_u64().unwrap() >= 1,
        "{payload:#}"
    );
    let results = payload["results"].as_array().unwrap();
    assert!(
        results.iter().any(|r| {
            r["proof_guidance"]["sound"] == true
                && r["proof_guidance"]["shared_delegate"]
                    .as_str()
                    .is_some_and(|d| d.starts_with("VeinShared."))
        }),
        "republished fleet index should surface a sound VeinShared delegate: {payload:#}"
    );
}

#[test]
fn prove_lean_goals_workflow_imports_shared_ncl_and_passes_lattice_import_check() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let workflow_path = manifest_dir.join("../../workflows/prove-lean-goals.ncl");
    assert!(
        workflow_path.is_file(),
        "missing workflow file: {}",
        workflow_path.display()
    );

    let text = fs::read_to_string(&workflow_path).unwrap();
    for shared_binding in [
        "(import \"./shared.ncl\").Port",
        "(import \"./shared.ncl\").Node",
        "(import \"./shared.ncl\").Edge",
        "(import \"./shared.ncl\").EnvVar",
        "(import \"./shared.ncl\").SecretEnvVar",
        "(import \"./shared.ncl\").NodeConfig",
        "(import \"./shared.ncl\").Meta",
        "(import \"./shared.ncl\").Workflow",
        "(import \"./shared.ncl\").shell_node",
        "(import \"./shared.ncl\").chain",
        "(import \"./shared.ncl\").shell_config_with",
    ] {
        assert!(
            text.contains(shared_binding),
            "prove-lean-goals.ncl must reuse `{shared_binding}`"
        );
    }
    for stage in [
        "build-verified-fleet-index",
        "retrieve-proof-templates",
        "verify-candidate-proofs",
        "extract-and-republish-index",
    ] {
        assert!(
            text.contains(stage),
            "prove-lean-goals.ncl must declare stage `{stage}`"
        );
    }

    let Some(lattice) = find_lattice_bin() else {
        return;
    };
    let scratch = ScratchDir::new("wave16-lattice-import");
    let out = Command::new(&lattice)
        .arg("--data-dir")
        .arg(&scratch.0)
        .arg("import")
        .arg(&workflow_path)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lattice import failed (bin={}):\n{}",
        lattice.display(),
        describe(&out)
    );
    let show = Command::new(&lattice)
        .arg("--data-dir")
        .arg(&scratch.0)
        .args(["workflow", "show", "prove-lean-goals"])
        .output()
        .unwrap();
    assert!(show.status.success(), "lattice workflow show failed:\n{}", describe(&show));
    let stdout = String::from_utf8_lossy(&show.stdout);
    assert!(stdout.contains("workflow_revision: blake3:"), "{stdout}");
    assert!(stdout.contains("name: prove-lean-goals"), "{stdout}");
    assert!(stdout.contains("nodes: 4"), "{stdout}");
    assert!(stdout.contains("edges: 3"), "{stdout}");

    // Confirm `prove-lean-goals.ncl` introduces zero duplicated Nickel bindings relative to
    // `workflows/shared.ncl`.
    let workflows_dir = manifest_dir.join("../../workflows");
    let ncl_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--extract-nickel",
            "shared.ncl",
            workflows_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(ncl_out.status.success(), "{}", describe(&ncl_out));
    let ncl_json = parse_json(&ncl_out);
    let touches_prove_dag = ncl_json["plan"]["actions"]
        .as_array()
        .is_some_and(|actions| {
            actions.iter().any(|a| {
                a["edits"].as_array().is_some_and(|edits| {
                    edits
                        .iter()
                        .any(|e| e["path"].as_str() == Some("prove-lean-goals.ncl"))
                })
            })
        });
    assert!(
        !touches_prove_dag,
        "prove-lean-goals.ncl must have zero duplicated Nickel bindings: {ncl_json:#}"
    );
}
