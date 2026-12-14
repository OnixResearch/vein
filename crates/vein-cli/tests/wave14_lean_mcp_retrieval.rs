//! End-to-end Wave 14 Lean 4 MCP proof retrieval & elaborated `Lean.Expr` fleet-index tests:
//! - `vein mcp` `vein_find_similar` with `unit_filter: "statement"` and `unit_filter: "proof"`
//! - Paired verified `proof_template` slicing for Lean `#statement`, elaborated Lean theorems,
//!   and Verus `#spec`
//! - `lean_elab_json` lookup without `repos`
//! - `vein --lean-elab-json <PATH> --build-fleet-index <OUT>` served via `VEIN_FLEET_INDEX`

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
        let dir = std::env::temp_dir().join(format!(
            "vein-w14-lean-mcp-{tag}-{}-{seq}",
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
fn mcp_lean_goal_statement_and_proof_retrieval_with_paired_proof_template() {
    let root = ScratchDir::new("lean-stmt-proof");
    let repo_dir = root.0.join("math-lib");
    let verified_lean = concat!(
        "theorem add_zero_right (x : Nat) : x + 0 = x := by\n",
        "  induction x with\n",
        "  | zero => rfl\n",
        "  | succ k ih =>\n",
        "    rw [Nat.succ_add]\n",
        "    rw [ih]\n",
        "\n",
        "theorem mul_one_right (y : Nat) : y * 1 = y := by\n",
        "  omega\n",
    );
    root.put("math-lib/lean/Arith.lean", verified_lean);

    let reqs = vec![
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": "theorem goal (n : Nat) : n + 0 = n := by sorry",
                    "language": "lean",
                    "unit_filter": "statement",
                    "repos": [repo_dir.to_str().unwrap()]
                }
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": concat!(
                        "theorem other_goal (m : Nat) : m + 1 = Nat.succ m := by\n",
                        "  induction m with\n",
                        "  | zero => rfl\n",
                        "  | succ j ih =>\n",
                        "    rw [Nat.succ_add]\n",
                        "    rw [ih]\n"
                    ),
                    "language": "lean",
                    "unit_filter": "proof",
                    "repos": [repo_dir.to_str().unwrap()]
                }
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": "theorem goal (n : Nat) : n + 0 = n := by sorry",
                    "language": "lean",
                    "unit_filter": "bogus",
                    "repos": [repo_dir.to_str().unwrap()]
                }
            }
        }),
    ];

    let responses = call_mcp_stdio(&reqs, None);
    assert_eq!(responses.len(), 3);

    // 1. Statement query matches ONLY `#statement` and attaches verified `proof_template`.
    let (is_err, stmt_body) = parse_tool_payload(&responses[0]);
    assert!(!is_err, "{stmt_body:#}");
    assert_eq!(stmt_body["unit_filter"], "statement", "{stmt_body:#}");
    let stmt_results = stmt_body["results"].as_array().unwrap();
    assert!(!stmt_results.is_empty(), "{stmt_body:#}");
    assert!(
        stmt_results.iter().all(|r| {
            r["symbol"].as_str().unwrap().ends_with("#statement")
                && r["counterpart_symbol"]
                    .as_str()
                    .unwrap()
                    .ends_with("#statement")
        }),
        "{stmt_body:#}"
    );
    let hit = &stmt_results[0];
    assert_eq!(hit["symbol"], "goal#statement", "{hit:#}");
    assert_eq!(
        hit["counterpart_symbol"], "add_zero_right#statement",
        "{hit:#}"
    );
    assert_eq!(hit["rule_id"], "vein/exact-clone", "{hit:#}");
    assert_eq!(hit["jaccard"], 1.0, "{hit:#}");
    let template = hit["proof_template"].as_str().unwrap();
    assert!(template.contains("theorem add_zero_right"), "{template}");
    assert!(template.contains("induction x with"), "{template}");
    assert!(!template.contains("mul_one_right"), "{template}");

    // 2. Proof query matches ONLY `#proof` and omits `proof_template`.
    let (is_err, proof_body) = parse_tool_payload(&responses[1]);
    assert!(!is_err, "{proof_body:#}");
    assert_eq!(proof_body["unit_filter"], "proof", "{proof_body:#}");
    assert_eq!(proof_body["result_count"], 1, "{proof_body:#}");
    let phit = &proof_body["results"][0];
    assert_eq!(phit["symbol"], "other_goal#proof", "{phit:#}");
    assert_eq!(
        phit["counterpart_symbol"], "add_zero_right#proof",
        "{phit:#}"
    );
    assert!(phit.get("proof_template").is_none(), "{phit:#}");

    // 3. Invalid `unit_filter` is rejected cleanly.
    let (is_err, err_msg) = parse_tool_payload(&responses[2]);
    assert!(is_err, "{err_msg:#}");
    assert!(
        err_msg.as_str().unwrap().contains("unknown `unit_filter`"),
        "{err_msg:#}"
    );
}

#[test]
fn mcp_lean_elab_json_direct_lookup_without_repos() {
    let root = ScratchDir::new("lean-elab-direct");
    let type_sexp = "(forall Nat (app (app (app Eq Nat) (app (app HAdd.hAdd #0) (nat 0))) #0))";
    let proof_sexp = "(lam Nat (app Nat.add_zero #0))";
    let elab_json = json!({
        "schema_version": 1,
        "decls": [
            {
                "name": "Vermilion.Core.add_zero",
                "kind": "theorem",
                "path": "Vermilion/Core.lean",
                "start_line": 14,
                "end_line": 18,
                "type_expr": type_sexp,
                "value_expr": proof_sexp,
                "is_private": false,
                "is_test": false
            },
            {
                "name": "Vermilion.Core.other_def",
                "kind": "def",
                "path": "Vermilion/Core.lean",
                "start_line": 20,
                "end_line": 25,
                "type_expr": "(forall Nat Nat)",
                "value_expr": "(lam Nat (app (app HAdd.hAdd #0) (nat 1)))",
                "is_private": false,
                "is_test": false
            }
        ]
    });
    let elab_path = root.put("elab/vermilion_core.json", &elab_json.to_string());

    let reqs = vec![
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": type_sexp,
                    "language": "lean",
                    "unit_filter": "statement",
                    "lean_elab_json": [elab_path.to_str().unwrap()]
                }
            }
        }),
        // Even without explicit `language`, querying `lean_elab_json` without `repos` defaults to Lean.
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": type_sexp,
                    "unit_filter": "statement",
                    "lean_elab_json": [elab_path.to_str().unwrap()]
                }
            }
        }),
    ];

    let responses = call_mcp_stdio(&reqs, None);
    assert_eq!(responses.len(), 2);
    for resp in &responses {
        let (is_err, body) = parse_tool_payload(resp);
        assert!(!is_err, "{body:#}");
        assert_eq!(body["snippet_wrapped_as"], "lean-elab-sexp", "{body:#}");
        assert_eq!(body["lean_elab_files_scanned"], 1, "{body:#}");
        assert_eq!(body["result_count"], 1, "{body:#}");
        let hit = &body["results"][0];
        assert_eq!(hit["rule_id"], "vein/exact-clone", "{hit:#}");
        assert_eq!(
            hit["counterpart_symbol"], "Vermilion::Core::add_zero#statement",
            "{hit:#}"
        );
        assert_eq!(hit["proof_template"], proof_sexp, "{hit:#}");
    }
}

#[test]
fn build_fleet_index_ingests_lean_elab_json_and_serves_via_vein_fleet_index() {
    let root = ScratchDir::new("fleet-elab");
    let leaf_repo = root.0.join("lean-leaf");
    root.put(
        "lean-leaf/lean/Surface.lean",
        concat!(
            "theorem surface_zero_add (x : Nat) : 0 + x = x := by\n",
            "  induction x with\n",
            "  | zero => rfl\n",
            "  | succ k ih => simp [Nat.add_succ, ih]\n",
        ),
    );

    let type_sexp = "(forall Nat (app (app (app Eq Nat) (app (app HAdd.hAdd #0) (nat 0))) #0))";
    let proof_sexp = "(lam Nat (app Nat.add_zero #0))";
    let elab_json = json!({
        "schema_version": 1,
        "decls": [
            {
                "name": "KernelLib.Arith.add_zero",
                "kind": "theorem",
                "path": "KernelLib/Arith.lean",
                "start_line": 7,
                "end_line": 11,
                "type_expr": type_sexp,
                "value_expr": proof_sexp,
                "is_private": false,
                "is_test": false
            }
        ]
    });
    let elab_path = root.put("kernel_arith.json", &elab_json.to_string());
    let fleet_path = root.0.join("verified-fleet-index.json");

    // 1. Build a fleet index combining BOTH a Lean repo AND `--lean-elab-json`.
    let build_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--lang",
            "lean",
            "--min-tokens",
            "6",
            "--lean-elab-json",
            elab_path.to_str().unwrap(),
            "--build-fleet-index",
            fleet_path.to_str().unwrap(),
            leaf_repo.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(build_out.status.success(), "{}", describe(&build_out));
    let build_summary: Value = serde_json::from_slice(&build_out.stdout).unwrap();
    assert_eq!(
        build_summary["mode"], "build-fleet-index",
        "{build_summary:#}"
    );
    assert_eq!(build_summary["crates"], 2, "{build_summary:#}");
    assert!(
        build_summary["functions"].as_u64().unwrap() >= 4,
        "expected both surface Lean and elaborated Lean units: {build_summary:#}"
    );

    // 2. Also verify standalone `--lean-elab-json --build-fleet-index` (zero repos).
    let elab_only_fleet = root.0.join("elab-only-fleet.json");
    let elab_only_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--min-tokens",
            "6",
            "--lean-elab-json",
            elab_path.to_str().unwrap(),
            "--build-fleet-index",
            elab_only_fleet.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        elab_only_out.status.success(),
        "{}",
        describe(&elab_only_out)
    );
    let elab_only_summary: Value = serde_json::from_slice(&elab_only_out.stdout).unwrap();
    assert_eq!(elab_only_summary["crates"], 1, "{elab_only_summary:#}");
    assert_eq!(elab_only_summary["functions"], 2, "{elab_only_summary:#}");

    // 3. Query `vein mcp` with ONLY `VEIN_FLEET_INDEX` set (no `repos`, no `lean_elab_json`):
    //    both elaborated S-expr lookup AND surface Lean statement lookup hit the fleet index!
    let reqs = vec![
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": type_sexp,
                    "language": "lean",
                    "unit_filter": "statement"
                }
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "vein_find_similar",
                "arguments": {
                    "snippet": "theorem goal (n : Nat) : 0 + n = n := by sorry",
                    "language": "lean",
                    "unit_filter": "statement"
                }
            }
        }),
    ];

    let responses = call_mcp_stdio(&reqs, Some(&fleet_path));
    assert_eq!(responses.len(), 2);

    let (is_err, elab_res) = parse_tool_payload(&responses[0]);
    assert!(!is_err, "{elab_res:#}");
    assert_eq!(elab_res["fleet_index_matches"], 1, "{elab_res:#}");
    assert_eq!(elab_res["result_count"], 1, "{elab_res:#}");
    let elab_hit = &elab_res["results"][0];
    assert_eq!(
        elab_hit["counterpart_symbol"], "kernel_arith::KernelLib::Arith::add_zero#statement",
        "{elab_hit:#}"
    );
    assert_eq!(elab_hit["proof_template"], proof_sexp, "{elab_hit:#}");

    let (is_err, surf_res) = parse_tool_payload(&responses[1]);
    assert!(!is_err, "{surf_res:#}");
    assert_eq!(surf_res["fleet_index_matches"], 1, "{surf_res:#}");
    assert_eq!(surf_res["result_count"], 1, "{surf_res:#}");
    assert_eq!(
        surf_res["results"][0]["counterpart_symbol"], "lean_leaf::surface_zero_add#statement",
        "{surf_res:#}"
    );
}

#[test]
fn mcp_verus_spec_retrieval_attaches_verified_proof_template() {
    let root = ScratchDir::new("verus-mcp");
    let repo_dir = root.0.join("verus-lib");
    root.put(
        "verus-lib/src/lib.rs",
        concat!(
            "verus! {\n",
            "    pub proof fn lemma_nonneg(x: nat, y: nat)\n",
            "        requires x <= y,\n",
            "        ensures x + 0 <= y,\n",
            "    {\n",
            "        let tmp = x + 0;\n",
            "        assert(tmp == x);\n",
            "        assert(tmp <= y);\n",
            "    }\n",
            "}\n",
        ),
    );

    let req = json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": concat!(
                    "verus! {\n",
                    "    pub proof fn goal_nonneg(a: nat, b: nat)\n",
                    "        requires a <= b,\n",
                    "        ensures a + 0 <= b,\n",
                    "    {\n",
                    "        admit();\n",
                    "    }\n",
                    "}\n"
                ),
                "language": "rust",
                "unit_filter": "statement",
                "repos": [repo_dir.to_str().unwrap()]
            }
        }
    });

    let responses = call_mcp_stdio(&[req], None);
    assert_eq!(responses.len(), 1);
    let (is_err, body) = parse_tool_payload(&responses[0]);
    assert!(!is_err, "{body:#}");
    assert_eq!(body["result_count"], 1, "{body:#}");
    let hit = &body["results"][0];
    assert_eq!(hit["symbol"], "goal_nonneg#spec", "{hit:#}");
    assert_eq!(hit["counterpart_symbol"], "lemma_nonneg#spec", "{hit:#}");
    let template = hit["proof_template"].as_str().unwrap();
    assert!(template.contains("pub proof fn lemma_nonneg"), "{template}");
    assert!(template.contains("assert(tmp <= y);"), "{template}");
}
