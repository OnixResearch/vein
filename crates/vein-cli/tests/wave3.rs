//! End-to-end Wave 3 CLI tests: `.vein.toml`, SARIF 2.1.0, CI baseline ratchet,
//! Cairn proposal emission, and `vein mcp` stdio server.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

const FN_ONE: &str = r#"
pub fn compute_alpha(input: &[u8], salt: usize) -> usize {
    let mut acc = salt;
    for b in input {
        acc = acc.wrapping_mul(31).wrapping_add(*b as usize);
    }
    acc ^ (acc >> 7)
}
"#;

const FN_TWO: &str = r#"
pub fn compute_beta(bytes: &[u8], seed: usize) -> usize {
    let mut total = seed;
    for byte in bytes {
        total = total.wrapping_mul(31).wrapping_add(*byte as usize);
    }
    total ^ (total >> 7)
}
"#;

const FN_THREE: &str = r#"
pub fn compute_gamma(slice: &[u8], init: usize) -> usize {
    let mut sum = init;
    for item in slice {
        sum = sum.wrapping_mul(31).wrapping_add(*item as usize);
    }
    sum ^ (sum >> 7)
}
"#;

struct TempRoot(PathBuf);

impl TempRoot {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "vein-cli-w3-{label}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_file(path: &Path, content: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, content).unwrap();
}

fn run_vein(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("--no-cache")
        .args(args)
        .output()
        .unwrap()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn sarif_output_is_valid_2_1_0_json() {
    let root = TempRoot::new("sarif");
    let repo = root.0.join("repo");
    write_file(&repo.join("src/lib.rs"), &format!("{FN_ONE}\n{FN_TWO}\n"));

    let out = run_vein(&["--sarif", "--min-tokens", "15", repo.to_str().unwrap()]);
    assert!(out.status.success(), "{}", stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["version"], "2.1.0");
    let results = doc["runs"][0]["results"].as_array().unwrap();
    assert_eq!(results.len(), 1);
    assert_eq!(results[0]["ruleId"], "VEIN001");
}

#[test]
fn baseline_ratchet_passes_when_unchanged_and_fails_on_new_clone() {
    let root = TempRoot::new("ratchet");
    let repo = root.0.join("repo");
    let baseline = root.0.join("baseline.json");
    write_file(&repo.join("src/lib.rs"), &format!("{FN_ONE}\n{FN_TWO}\n"));

    let save = run_vein(&[
        "--min-tokens",
        "15",
        "--save-baseline",
        baseline.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(save.status.success(), "{}", stderr(&save));
    assert!(baseline.is_file());

    let pass = run_vein(&[
        "--json",
        "--min-tokens",
        "15",
        "--baseline",
        baseline.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(pass.status.success(), "{}", stderr(&pass));
    let pass_json: serde_json::Value = serde_json::from_slice(&pass.stdout).unwrap();
    assert_eq!(pass_json["ratchet"]["passed"], true);

    // Add a third copy -> cluster grows -> ratchet must fail with non-zero exit.
    write_file(
        &repo.join("src/lib.rs"),
        &format!("{FN_ONE}\n{FN_TWO}\n{FN_THREE}\n"),
    );
    let fail = run_vein(&[
        "--json",
        "--min-tokens",
        "15",
        "--baseline",
        baseline.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(!fail.status.success(), "expected ratchet failure");
    let fail_json: serde_json::Value = serde_json::from_slice(&fail.stdout).unwrap();
    assert_eq!(fail_json["ratchet"]["passed"], false);
}

#[test]
fn config_file_allowlist_and_exclude_apply_and_cairn_emits_proposals() {
    let root = TempRoot::new("config-cairn");
    let repo = root.0.join("fleet");
    write_file(
        &repo.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write_file(
        &repo.join("crates/core/Cargo.toml"),
        "[package]\nname = \"fleet-core\"\n",
    );
    write_file(&repo.join("crates/core/src/lib.rs"), "pub fn noop() {}\n");
    write_file(
        &repo.join("crates/a/Cargo.toml"),
        "[package]\nname = \"a\"\n[dependencies]\nfleet-core = { path = \"../core\" }\n",
    );
    write_file(&repo.join("crates/a/src/lib.rs"), FN_ONE);
    write_file(
        &repo.join("crates/b/Cargo.toml"),
        "[package]\nname = \"b\"\n[dependencies]\nfleet-core = { path = \"../core\" }\n",
    );
    write_file(&repo.join("crates/b/src/lib.rs"), FN_TWO);
    write_file(&repo.join("crates/ignored/src/lib.rs"), FN_THREE);

    let cfg_path = root.0.join("vein.toml");
    write_file(
        &cfg_path,
        "min_fn_tokens = 15\nexclude = [\"crates/ignored/**\"]\n",
    );
    let cairn_dir = root.0.join("cairn-out");

    let out = run_vein(&[
        "--json",
        "--config",
        cfg_path.to_str().unwrap(),
        "--emit-cairn",
        cairn_dir.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr(&out));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    // Ignored crate was excluded, leaving only (a, b) = 1 match.
    assert_eq!(report["matches"].as_array().unwrap().len(), 1);

    let entries: Vec<_> = fs::read_dir(&cairn_dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(entries.len(), 1);
    let proposal = fs::read_to_string(entries[0].join("proposal.md")).unwrap();
    assert!(proposal.contains("fleet-core"), "{proposal}");
    assert!(entries[0].join("tasks.md").is_file());

    // Now allowlist `compute_alpha` via config and verify the match disappears.
    write_file(
        &cfg_path,
        "min_fn_tokens = 15\nexclude = [\"crates/ignored/**\"]\n[allowlist]\nsymbols = [\"compute_alpha\"]\n",
    );
    let filtered = run_vein(&[
        "--json",
        "--config",
        cfg_path.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(filtered.status.success(), "{}", stderr(&filtered));
    let filtered_json: serde_json::Value = serde_json::from_slice(&filtered.stdout).unwrap();
    assert_eq!(filtered_json["matches"].as_array().unwrap().len(), 0);
}

#[test]
fn vein_mcp_stdio_finds_similar_function() {
    let root = TempRoot::new("mcp");
    let repo = root.0.join("repo");
    write_file(&repo.join("src/lib.rs"), FN_ONE);

    let mut child = Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let call = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": FN_TWO,
                "repos": [repo.to_str().unwrap()],
                "min_tokens": 15
            }
        }
    });
    {
        let stdin = child.stdin.as_mut().unwrap();
        writeln!(
            stdin,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{}}}}"
        )
        .unwrap();
        writeln!(stdin, "{call}").unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    let stdout = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 2, "expected 2 JSON-RPC responses: {stdout}");
    let resp: serde_json::Value = serde_json::from_str(lines[1]).unwrap();
    assert_eq!(resp["result"]["isError"], false);
    let text = resp["result"]["content"][0]["text"].as_str().unwrap();
    assert!(text.contains("compute_alpha"), "{text}");
}

#[cfg(unix)]
#[test]
fn ancestor_symlinks_are_rejected_for_baseline_cairn_and_mneme() {
    use std::os::unix::fs::symlink;

    let root = TempRoot::new("symlink-ancestors");
    let repo = root.0.join("repo");
    write_file(&repo.join("src/lib.rs"), &format!("{FN_ONE}\n{FN_TWO}\n"));

    let victim = root.0.join("victim");
    fs::create_dir_all(&victim).unwrap();
    let sym_dir = root.0.join("sym_dir");
    symlink(&victim, &sym_dir).unwrap();

    // 1. --save-baseline sym_dir/sub/base.json must fail without creating victim/sub.
    let base_out = sym_dir.join("sub/base.json");
    let out_base = run_vein(&[
        "--min-tokens",
        "15",
        "--save-baseline",
        base_out.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(
        !out_base.status.success(),
        "expected --save-baseline through symlink ancestor to fail"
    );
    assert!(
        stderr(&out_base).contains("symlink"),
        "expected symlink error, got: {}",
        stderr(&out_base)
    );
    assert!(
        !victim.join("sub").exists(),
        "must not create directories inside symlink target"
    );

    // 2. --emit-cairn sym_dir/cairn_sub must fail without creating victim/cairn_sub.
    let cairn_out = sym_dir.join("cairn_sub");
    let out_cairn = run_vein(&[
        "--min-tokens",
        "15",
        "--emit-cairn",
        cairn_out.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(
        !out_cairn.status.success(),
        "expected --emit-cairn through symlink ancestor to fail"
    );
    assert!(
        stderr(&out_cairn).contains("symlink"),
        "expected symlink error, got: {}",
        stderr(&out_cairn)
    );
    assert!(
        !victim.join("cairn_sub").exists(),
        "must not create Cairn directory inside symlink target"
    );

    // 3. --emit-mneme sym_dir/mneme_sub/cmd.json must fail without creating victim/mneme_sub.
    let mneme_out = sym_dir.join("mneme_sub/cmd.json");
    let out_mneme = run_vein(&[
        "--min-tokens",
        "15",
        "--emit-mneme",
        mneme_out.to_str().unwrap(),
        "--base-rev",
        "deadbeef",
        "--scope",
        "project:test",
        "--idempotency-key",
        "k1",
        repo.to_str().unwrap(),
    ]);
    assert!(
        !out_mneme.status.success(),
        "expected --emit-mneme through symlink ancestor to fail"
    );
    assert!(
        stderr(&out_mneme).contains("symlink"),
        "expected symlink error, got: {}",
        stderr(&out_mneme)
    );
    assert!(
        !victim.join("mneme_sub").exists(),
        "must not create Mneme parent dir inside symlink target"
    );
}

#[test]
fn allowlist_in_cross_repo_only_mode_drops_ghost_single_repo_clusters() {
    let root = TempRoot::new("allowlist-cross-repo");
    let repo_a = root.0.join("repo-a");
    let repo_b = root.0.join("repo-b");
    let ty_a = "pub struct WireA { pub id: String, pub count: u64, pub active: bool }\n";
    let ty_b = "pub struct WireB { pub id: String, pub count: u64, pub active: bool }\n";
    let ty_c = "pub struct WireC { pub id: String, pub count: u64, pub active: bool }\n";
    write_file(&repo_a.join("src/a1.rs"), &format!("{FN_ONE}\n{ty_a}"));
    write_file(&repo_a.join("src/a2.rs"), &format!("{FN_TWO}\n{ty_b}"));
    write_file(&repo_b.join("src/b1.rs"), &format!("{FN_THREE}\n{ty_c}"));

    let cfg_path = root.0.join("vein.toml");
    write_file(
        &cfg_path,
        concat!(
            "min_fn_tokens = 15\n",
            "[allowlist]\n",
            "symbols = [\"repo-b::src/b1.rs::compute_gamma\", \"repo-b::src/b1.rs::WireC\"]\n",
        ),
    );

    // Multi-repo scan defaults to CrossRepoOnly: allowlisting the sole repo-b member
    // must drop both matches and the single-repo ghost clusters in repo-a.
    let out = run_vein(&[
        "--json",
        "--config",
        cfg_path.to_str().unwrap(),
        repo_a.to_str().unwrap(),
        repo_b.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["matches"].as_array().unwrap().len(), 0, "{doc}");
    assert_eq!(doc["clusters"].as_array().unwrap().len(), 0, "{doc}");
    assert_eq!(
        doc["structural_type_clusters"].as_array().unwrap().len(),
        0,
        "{doc}"
    );
}

#[test]
fn baseline_ratchet_distinguishes_function_and_method_clusters_and_emits_extract_ratchet_json() {
    let root = TempRoot::new("ratchet-kind-and-extract");
    let repo_a = root.0.join("repo-a");
    let repo_b = root.0.join("repo-b");
    let baseline = root.0.join("baseline.json");
    let cfg_path = root.0.join("vein.toml");

    write_file(&repo_a.join("src/lib.rs"), FN_ONE);
    write_file(&repo_b.join("src/lib.rs"), FN_TWO);
    write_file(
        &cfg_path,
        "min_fn_tokens = 15\n[ratchet]\nmax_new_seams = 10\nmax_new_clusters = 0\n",
    );

    let save = run_vein(&[
        "--config",
        cfg_path.to_str().unwrap(),
        "--save-baseline",
        baseline.to_str().unwrap(),
        repo_a.to_str().unwrap(),
        repo_b.to_str().unwrap(),
    ]);
    assert!(save.status.success(), "{}", stderr(&save));

    // Add two associated methods with the exact same normalized body as the baseline functions.
    let method_a = format!("pub struct S1;\nimpl S1 {{\n{FN_ONE}}}\n");
    let method_b = format!("pub struct S2;\nimpl S2 {{\n{FN_TWO}}}\n");
    write_file(&repo_a.join("src/lib.rs"), &format!("{FN_ONE}\n{method_a}"));
    write_file(&repo_b.join("src/lib.rs"), &format!("{FN_TWO}\n{method_b}"));

    // Even with max_new_seams = 10, max_new_clusters = 0 MUST fail on the new Method cluster.
    let check = run_vein(&[
        "--json",
        "--config",
        cfg_path.to_str().unwrap(),
        "--baseline",
        baseline.to_str().unwrap(),
        repo_a.to_str().unwrap(),
        repo_b.to_str().unwrap(),
    ]);
    assert!(
        !check.status.success(),
        "expected new Method cluster to fail ratchet: {}",
        String::from_utf8_lossy(&check.stdout)
    );
    let doc: serde_json::Value = serde_json::from_slice(&check.stdout).unwrap();
    assert_eq!(doc["ratchet"]["passed"], false, "{doc}");
    assert_eq!(
        doc["ratchet"]["new_clusters"].as_array().unwrap().len(),
        1,
        "{doc}"
    );
    assert_eq!(doc["ratchet"]["new_clusters"][0]["kind"], "method", "{doc}");

    // --extract --json --baseline must include the "ratchet" payload field.
    let extract = run_vein(&[
        "--extract",
        "--json",
        "--config",
        cfg_path.to_str().unwrap(),
        "--baseline",
        baseline.to_str().unwrap(),
        repo_a.to_str().unwrap(),
        repo_b.to_str().unwrap(),
    ]);
    assert!(!extract.status.success(), "expected ratchet failure");
    let ext_doc: serde_json::Value = serde_json::from_slice(&extract.stdout).unwrap();
    assert_eq!(ext_doc["ratchet"]["passed"], false, "{ext_doc}");
    assert_eq!(
        ext_doc["ratchet"]["new_clusters"].as_array().unwrap().len(),
        1,
        "{ext_doc}"
    );
}

#[test]
fn vein_mcp_stdio_ast_wrapping_and_invalid_id_sanitization() {
    let root = TempRoot::new("mcp-ast-and-id");
    let repo = root.0.join("repo");
    write_file(
        &repo.join("src/lib.rs"),
        concat!(
            "pub fn free_digest(input: &[u8], salt: usize) -> usize {\n",
            "    let mut acc = salt;\n",
            "    for b in input {\n",
            "        acc = acc.wrapping_mul(31).wrapping_add(*b as usize);\n",
            "    }\n",
            "    acc ^ (acc >> 7)\n",
            "}\n",
            "pub struct Hasher { seed: usize }\n",
            "impl Hasher {\n",
            "    pub fn digest<F: Fn(u8) -> usize>(&self, raw: &[u8], map: F) -> usize {\n",
            "        let mut total = self.seed;\n",
            "        for byte in raw {\n",
            "            total = total.wrapping_add(map(*byte).wrapping_mul(31));\n",
            "        }\n",
            "        total.wrapping_add(raw.len())\n",
            "    }\n",
            "}\n",
        ),
    );

    let mut child = Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let doc_fn = concat!(
        "/// Wraps fn helper(&self)\n",
        "pub fn candidate_free(bytes: &[u8], seed: usize) -> usize {\n",
        "    let mut total = seed;\n",
        "    for byte in bytes {\n",
        "        total = total.wrapping_mul(31).wrapping_add(*byte as usize);\n",
        "    }\n",
        "    total ^ (total >> 7)\n",
        "}\n",
    );
    let generic_method = concat!(
        "pub fn checksum<G: Fn(u8) -> usize>(&self, data: &[u8], project: G) -> usize {\n",
        "    let mut acc = self.seed;\n",
        "    for b in data {\n",
        "        acc = acc.wrapping_add(project(*b).wrapping_mul(31));\n",
        "    }\n",
        "    acc.wrapping_add(data.len())\n",
        "}\n",
    );

    let req_free = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": doc_fn,
                "repos": [repo.to_str().unwrap()],
                "min_tokens": 15
            }
        }
    });
    let req_method = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": generic_method,
                "repos": [repo.to_str().unwrap()],
                "min_tokens": 15
            }
        }
    });
    {
        let stdin = child.stdin.as_mut().unwrap();
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":{{"bad":1}},"method":"ping"}}"#
        )
        .unwrap();
        writeln!(stdin, "{req_free}").unwrap();
        writeln!(stdin, "{req_method}").unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    let stdout = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<serde_json::Value> = stdout
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 3, "{stdout}");

    // 1. Non-scalar id is sanitized to null per JSON-RPC 2.0 §5.
    assert_eq!(lines[0]["id"], serde_json::Value::Null, "{}", lines[0]);
    assert_eq!(lines[0]["error"]["code"], -32600, "{}", lines[0]);

    // 2. Doc-comment free fn wraps as "file" and matches free_digest.
    let free_payload: serde_json::Value =
        serde_json::from_str(lines[1]["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(free_payload["snippet_wrapped_as"], "file", "{free_payload}");
    assert_eq!(free_payload["result_count"], 1, "{free_payload}");
    assert_eq!(
        free_payload["results"][0]["counterpart_symbol"],
        "free_digest"
    );

    // 3. Generic method with Fn(...) bound wraps as "impl-method" and matches Hasher::digest.
    let method_payload: serde_json::Value =
        serde_json::from_str(lines[2]["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(
        method_payload["snippet_wrapped_as"], "impl-method",
        "{method_payload}"
    );
    assert_eq!(method_payload["result_count"], 1, "{method_payload}");
    assert_eq!(
        method_payload["results"][0]["counterpart_symbol"],
        "Hasher::digest"
    );
}

#[test]
fn cli_blocks_flag_preserves_config_min_block_tokens() {
    let root = TempRoot::new("blocks-config-threshold");
    let repo = root.0.join("repo");
    let src = r#"
pub fn host_a(xs: &[u64]) -> u64 {
    let mut out = 1u64;
    if xs.len() > 2 {
        let mut s = 0u64;
        for v in xs {
            s = s.wrapping_add(*v * 7);
        }
        out = s ^ 11;
    }
    out + 100
}

pub fn host_b(ys: &[u64]) -> u64 {
    let mut res = 9u64;
    if ys.len() > 2 {
        let mut t = 0u64;
        for w in ys {
            t = t.wrapping_add(*w * 7);
        }
        res = t ^ 11;
    }
    res.wrapping_mul(3).wrapping_add(42)
}
"#;
    write_file(&repo.join("src/lib.rs"), src);
    let cfg_path = root.0.join("vein.toml");
    // Set min_block_tokens very high so no sub-function blocks qualify when respected.
    write_file(&cfg_path, "min_block_tokens = 500\n");

    let out = run_vein(&[
        "--json",
        "--blocks",
        "--config",
        cfg_path.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let has_block = doc["matches"]
        .as_array()
        .unwrap()
        .iter()
        .any(|m| m["kind"] == "block");
    assert!(
        !has_block,
        "--blocks without --min-tokens should preserve min_block_tokens = 500: {doc}"
    );
}
