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
