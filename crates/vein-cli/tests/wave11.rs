//! Wave 11 end-to-end integration tests:
//! - `--apply-edits <EDITS_JSON>` happy path with `--verify-auto` (JSON + default `.` human mode)
//! - `--apply-edits <EDITS_JSON>` byte-for-byte rollback & non-zero exit on broken Rust edit
//! - `--apply-edits <EDITS_JSON>` atomic pre-write rejection of `../` path traversal & symlinks
//! - `--extract --apply --verify-auto` end-to-end on a temporary Cargo crate

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

use vein_core::extract::{FileEdit, FileEditKind};

const CARGO_TOML: &str = r#"[package]
name = "wave11-demo"
version = "0.1.0"
edition = "2024"
"#;

const SIMPLE_LIB: &str = r#"pub fn compute_sum(a: usize, b: usize) -> usize {
    a.wrapping_add(b)
}
"#;

const SAME_FILE_EXACT: &str = r#"pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
    let mut acc = 0usize;
    for b in input_bytes {
        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if expected_hex.is_empty() {
        return Err("empty".to_owned());
    }
    if acc == 0 {
        return Err("zero".to_owned());
    }
    Ok(acc.wrapping_add(expected_hex.len()))
}

pub fn check_hash_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
    let mut total = 0usize;
    for byte in raw_data {
        total = total.wrapping_add((*byte as usize).wrapping_mul(31));
    }
    if target_digest.is_empty() {
        return Err("empty".to_owned());
    }
    if total == 0 {
        return Err("zero".to_owned());
    }
    Ok(total.wrapping_add(target_digest.len()))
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
            "vein-wave11-{label}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn describe(output: &Output) -> String {
    format!(
        "status={} stdout={} stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn run_vein(args: &[&str], target_dir: &Path, cwd: Option<&Path>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_vein"));
    cmd.env("VEIN_VERIFY_TARGET_DIR", target_dir);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    cmd.args(args).output().unwrap()
}

#[test]
fn apply_edits_happy_path_with_verify_auto_updates_file_and_supports_default_cwd() {
    let root = TempRoot::new("apply-edits-ok");
    let crate_dir = root.path().join("demo-crate");
    let target_dir = root.path().join("verify-target");
    write_file(&crate_dir.join("Cargo.toml"), CARGO_TOML);
    write_file(&crate_dir.join("src/lib.rs"), SIMPLE_LIB);

    let old_expr = "a.wrapping_add(b)";
    let start_byte = SIMPLE_LIB.find(old_expr).unwrap();
    let end_byte = start_byte + old_expr.len();
    let edits = vec![FileEdit {
        repo: "demo-crate".to_owned(),
        path: "src/lib.rs".to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement: "a.saturating_add(b)".to_owned(),
        description: "switch to saturating_add".to_owned(),
    }];
    let edits_path = root.path().join("edits.json");
    write_file(&edits_path, &serde_json::to_string_pretty(&edits).unwrap());

    let output = run_vein(
        &[
            "--json",
            "--apply-edits",
            edits_path.to_str().unwrap(),
            "--verify-auto",
            crate_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(output.status.success(), "{}", describe(&output));
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(json["mode"], "apply-edits", "{json:#}");
    assert_eq!(json["repo"], "demo-crate", "{json:#}");
    assert_eq!(json["files_touched"], serde_json::json!(["src/lib.rs"]));
    assert_eq!(json["status"], "applied", "{json:#}");
    assert_eq!(json["verified"], true, "{json:#}");
    assert!(json["error"].is_null(), "{json:#}");

    let updated = fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap();
    assert!(updated.contains("a.saturating_add(b)"), "{updated}");
    assert!(!updated.contains("wrapping_add"), "{updated}");

    // Second edit using default target directory (`.`) and human output.
    let start_byte = updated.find("a.saturating_add(b)").unwrap();
    let end_byte = start_byte + "a.saturating_add(b)".len();
    let edits2 = vec![FileEdit {
        repo: "demo-crate".to_owned(),
        path: "src/lib.rs".to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement: "a.wrapping_add(b).wrapping_add(1)".to_owned(),
        description: "add 1".to_owned(),
    }];
    let edits2_path = root.path().join("edits2.json");
    write_file(
        &edits2_path,
        &serde_json::to_string_pretty(&edits2).unwrap(),
    );

    let output2 = run_vein(
        &[
            "--apply-edits",
            edits2_path.to_str().unwrap(),
            "--verify-auto",
        ],
        &target_dir,
        Some(&crate_dir),
    );
    assert!(output2.status.success(), "{}", describe(&output2));
    let stdout2 = String::from_utf8_lossy(&output2.stdout);
    assert!(stdout2.contains("applied (verified)"), "{stdout2}");
    assert!(stdout2.contains("src/lib.rs"), "{stdout2}");
    assert!(
        fs::read_to_string(crate_dir.join("src/lib.rs"))
            .unwrap()
            .contains("wrapping_add(1)")
    );
}

#[test]
fn apply_edits_broken_rust_rolls_back_byte_for_byte_and_exits_nonzero() {
    let root = TempRoot::new("apply-edits-rollback");
    let crate_dir = root.path().join("broken-crate");
    let target_dir = root.path().join("verify-target");
    write_file(&crate_dir.join("Cargo.toml"), CARGO_TOML);
    write_file(&crate_dir.join("src/lib.rs"), SIMPLE_LIB);
    let original_bytes = fs::read(crate_dir.join("src/lib.rs")).unwrap();

    let old_expr = "a.wrapping_add(b)";
    let start_byte = SIMPLE_LIB.find(old_expr).unwrap();
    let end_byte = start_byte + old_expr.len();
    let broken_edits = vec![FileEdit {
        repo: "broken-crate".to_owned(),
        path: "src/lib.rs".to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement: "let bad: usize = \"not_a_usize\"; bad".to_owned(),
        description: "introduce type error".to_owned(),
    }];
    let edits_path = root.path().join("broken-edits.json");
    write_file(
        &edits_path,
        &serde_json::to_string_pretty(&broken_edits).unwrap(),
    );

    let output = run_vein(
        &[
            "--json",
            "--apply-edits",
            edits_path.to_str().unwrap(),
            "--verify-auto",
            crate_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(!output.status.success(), "{}", describe(&output));
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(json["mode"], "apply-edits", "{json:#}");
    assert_eq!(json["status"], "rolled-back", "{json:#}");
    assert_eq!(json["verified"], false, "{json:#}");
    assert!(
        json["error"]
            .as_str()
            .is_some_and(|e| e.contains("verification exited")),
        "{json:#}"
    );

    // Original bytes must be restored identically.
    let restored_bytes = fs::read(crate_dir.join("src/lib.rs")).unwrap();
    assert_eq!(restored_bytes, original_bytes);
}

#[test]
fn apply_edits_rejects_path_traversal_untouched() {
    let root = TempRoot::new("apply-edits-traversal");
    let crate_dir = root.path().join("safe-crate");
    let target_dir = root.path().join("verify-target");
    let outside = root.path().join("outside.rs");
    let outside_sentinel = "// untouched sentinel outside repo\n";
    write_file(&crate_dir.join("Cargo.toml"), CARGO_TOML);
    write_file(&crate_dir.join("src/lib.rs"), SIMPLE_LIB);
    write_file(&outside, outside_sentinel);

    let old_expr = "a.wrapping_add(b)";
    let start_byte = SIMPLE_LIB.find(old_expr).unwrap();
    let end_byte = start_byte + old_expr.len();
    let edits = vec![
        FileEdit {
            repo: "safe-crate".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte,
            end_byte,
            replacement: "a.saturating_add(b)".to_owned(),
            description: "valid edit paired with traversal".to_owned(),
        },
        FileEdit {
            repo: "safe-crate".to_owned(),
            path: "../outside.rs".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "pub fn pwn() {}\n".to_owned(),
            description: "path traversal attempt".to_owned(),
        },
    ];
    let edits_path = root.path().join("traversal-edits.json");
    write_file(&edits_path, &serde_json::to_string_pretty(&edits).unwrap());

    let output = run_vein(
        &[
            "--json",
            "--apply-edits",
            edits_path.to_str().unwrap(),
            crate_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(!output.status.success(), "{}", describe(&output));
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(json["mode"], "apply-edits", "{json:#}");
    assert_eq!(json["status"], "failed", "{json:#}");
    assert_eq!(json["verified"], false, "{json:#}");
    assert!(
        json["error"]
            .as_str()
            .is_some_and(|e| e.contains("unsafe destination")),
        "{json:#}"
    );
    assert_eq!(fs::read_to_string(&outside).unwrap(), outside_sentinel);
    assert_eq!(
        fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap(),
        SIMPLE_LIB
    );

    #[cfg(unix)]
    {
        let linked_target = root.path().join("linked-outside");
        fs::create_dir_all(&linked_target).unwrap();
        std::os::unix::fs::symlink(&linked_target, crate_dir.join("src/linked")).unwrap();
        let symlink_edits = vec![FileEdit {
            repo: "safe-crate".to_owned(),
            path: "src/linked/escape.rs".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "pub fn escaped() {}\n".to_owned(),
            description: "symlink traversal attempt".to_owned(),
        }];
        let symlink_edits_path = root.path().join("symlink-edits.json");
        write_file(
            &symlink_edits_path,
            &serde_json::to_string_pretty(&symlink_edits).unwrap(),
        );
        let sym_out = run_vein(
            &[
                "--json",
                "--apply-edits",
                symlink_edits_path.to_str().unwrap(),
                crate_dir.to_str().unwrap(),
            ],
            &target_dir,
            None,
        );
        assert!(!sym_out.status.success(), "{}", describe(&sym_out));
        let sym_json: serde_json::Value = serde_json::from_slice(&sym_out.stdout).unwrap();
        assert_eq!(sym_json["status"], "failed", "{sym_json:#}");
        assert!(
            sym_json["error"]
                .as_str()
                .is_some_and(|e| e.contains("symlink")),
            "{sym_json:#}"
        );
        assert!(!linked_target.join("escape.rs").exists());
    }
}

#[test]
fn extract_apply_verify_auto_end_to_end_on_temp_cargo_crate() {
    let root = TempRoot::new("extract-verify-auto");
    let crate_dir = root.path().join("auto-verify-crate");
    let target_dir = root.path().join("verify-target");
    write_file(&crate_dir.join("Cargo.toml"), CARGO_TOML);
    write_file(&crate_dir.join("src/lib.rs"), SAME_FILE_EXACT);

    let output = run_vein(
        &[
            "--no-cache",
            "--json",
            "--extract",
            "--apply",
            "--verify-auto",
            crate_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(output.status.success(), "{}", describe(&output));
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let outcomes = json["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 1, "{json:#}");
    assert_eq!(outcomes[0]["status"], "applied", "{json:#}");
    assert_eq!(outcomes[0]["verified"], true, "{json:#}");

    let updated = fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap();
    assert!(
        updated.contains("verify_digest_alpha(raw_data, target_digest)"),
        "expected delegated body in updated src/lib.rs:\n{updated}"
    );
}

#[test]
fn build_and_check_fleet_index_catches_leaf_duplicate_and_self_excludes() {
    let root = TempRoot::new("fleet-index-cli");
    let leaf_dir = root.path().join("content-identity-core");
    let consumer_dir = root.path().join("consumer-app");
    let index_path = root.path().join("fleet-index.json");
    let target_dir = root.path().join("verify-target");

    write_file(
        &leaf_dir.join("Cargo.toml"),
        "[package]\nname = \"content-identity-core\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &leaf_dir.join("src/lib.rs"),
        r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
"#,
    );

    write_file(
        &consumer_dir.join("Cargo.toml"),
        "[package]\nname = \"consumer-app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &consumer_dir.join("src/lib.rs"),
        r#"fn local_check_digest(input: &str) -> bool {
    input.len() == 64 && input.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
"#,
    );

    let build_out = run_vein(
        &[
            "--json",
            "--build-fleet-index",
            index_path.to_str().unwrap(),
            leaf_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(build_out.status.success(), "{}", describe(&build_out));
    let build_json: serde_json::Value = serde_json::from_slice(&build_out.stdout).unwrap();
    assert_eq!(build_json["mode"], "build-fleet-index", "{build_json:#}");
    assert_eq!(build_json["crates"], 1, "{build_json:#}");
    assert_eq!(build_json["functions"], 2, "{build_json:#}");
    assert!(index_path.is_file());

    // Self-check on the leaf crate itself must pass with 0 diagnostics.
    let self_out = run_vein(
        &[
            "--json",
            "--fleet-index",
            index_path.to_str().unwrap(),
            "--fail-on-fleet-seams",
            leaf_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(self_out.status.success(), "{}", describe(&self_out));
    let self_json: serde_json::Value = serde_json::from_slice(&self_out.stdout).unwrap();
    assert_eq!(self_json["diagnostic_count"], 0, "{self_json:#}");

    // Checking the consumer app must catch the duplicate and exit non-zero under --fail-on-fleet-seams.
    let check_out = run_vein(
        &[
            "--json",
            "--fleet-index",
            index_path.to_str().unwrap(),
            "--fail-on-fleet-seams",
            consumer_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(!check_out.status.success(), "{}", describe(&check_out));
    let check_json: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
    assert_eq!(check_json["mode"], "fleet-index", "{check_json:#}");
    assert_eq!(check_json["diagnostic_count"], 1, "{check_json:#}");
    let diag = &check_json["diagnostics"][0];
    assert_eq!(diag["rule_id"], "vein/fleet-leaf-duplicate", "{diag:#}");
    assert_eq!(
        diag["counterpart_symbol"], "content_identity_core::is_blake3_hex",
        "{diag:#}"
    );
    assert!(
        diag["message"]
            .as_str()
            .is_some_and(|m| m.contains("delegate to `content_identity_core::is_blake3_hex")),
        "{diag:#}"
    );
}

#[test]
fn mcp_find_similar_uses_warm_fleet_index_without_repos() {
    use std::io::Write;
    use std::process::Stdio;

    let root = TempRoot::new("mcp-fleet-index");
    let leaf_dir = root.path().join("secret-screen-core");
    let index_path = root.path().join("fleet-index.json");
    let target_dir = root.path().join("verify-target");

    write_file(
        &leaf_dir.join("Cargo.toml"),
        "[package]\nname = \"secret-screen-core\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &leaf_dir.join("src/lib.rs"),
        r#"pub fn is_github_pat(value: &str) -> bool {
    let trimmed = value.trim();
    trimmed.len() >= 20 && (trimmed.starts_with("ghp_") || trimmed.starts_with("github_pat_"))
}
"#,
    );

    let build_out = run_vein(
        &[
            "--build-fleet-index",
            index_path.to_str().unwrap(),
            leaf_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(build_out.status.success(), "{}", describe(&build_out));

    let req = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": "fn looks_like_gh(val: &str) -> bool { let t = val.trim(); t.len() >= 20 && (t.starts_with(\"ghp_\") || t.starts_with(\"github_pat_\")) }",
                "fleet_index": index_path.to_str().unwrap(),
                "min_tokens": 8
            }
        }
    });

    let mut child = Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let stdin = child.stdin.as_mut().unwrap();
        writeln!(stdin, "{req}").unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{}", describe(&output));
    let line = String::from_utf8(output.stdout).unwrap();
    let resp: serde_json::Value = serde_json::from_str(line.trim()).unwrap();
    assert_eq!(resp["result"]["isError"], false, "{resp:#}");
    let body_text = resp["result"]["content"][0]["text"].as_str().unwrap();
    let body: serde_json::Value = serde_json::from_str(body_text).unwrap();
    assert_eq!(body["fleet_index_matches"], 1, "{body:#}");
    assert_eq!(body["files_scanned"], 0, "{body:#}");
    assert_eq!(
        body["results"][0]["counterpart_symbol"], "secret_screen_core::is_github_pat",
        "{body:#}"
    );
}

#[test]
fn build_fleet_index_honors_custom_lib_name_path_and_skips_binary_only_crates() {
    let root = TempRoot::new("fleet-index-lib-and-bin");
    let custom_dir = root.path().join("custom-pkg");
    let bin_dir = root.path().join("bin-only-app");
    let index_path = root.path().join("fleet-index.json");
    let target_dir = root.path().join("verify-target");

    write_file(
        &custom_dir.join("Cargo.toml"),
        "[package]\nname = \"custom-pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nname = \"custom-leaf\"\npath = \"src/custom_entry.rs\"\n",
    );
    write_file(
        &custom_dir.join("src/custom_entry.rs"),
        r#"pub fn is_valid_token(s: &str) -> bool {
    let trimmed = s.trim();
    trimmed.len() == 32 && trimmed.bytes().all(|b| b.is_ascii_hexdigit())
}
"#,
    );

    // Default binary-only crate: NO `[[bin]]`, NO `[lib]`, NO `src/lib.rs`, only `src/main.rs` + `src/helpers.rs`.
    write_file(
        &bin_dir.join("Cargo.toml"),
        "[package]\nname = \"bin-only-app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &bin_dir.join("src/main.rs"),
        "mod helpers;\nfn main() { let _ = helpers::cli_only_hash(\"abc\"); }\n",
    );
    write_file(
        &bin_dir.join("src/helpers.rs"),
        r#"pub fn cli_only_hash(s: &str) -> usize {
    let mut acc = 0usize;
    for b in s.bytes() {
        acc = acc.wrapping_mul(31).wrapping_add(b as usize);
    }
    acc
}
"#,
    );

    let build_out = run_vein(
        &[
            "--json",
            "--build-fleet-index",
            index_path.to_str().unwrap(),
            custom_dir.to_str().unwrap(),
            bin_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(build_out.status.success(), "{}", describe(&build_out));
    let build_json: serde_json::Value = serde_json::from_slice(&build_out.stdout).unwrap();
    assert_eq!(build_json["crates"], 1, "{build_json:#}");
    assert_eq!(build_json["functions"], 1, "{build_json:#}");

    let index_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&index_path).unwrap()).unwrap();
    assert_eq!(index_json["crates"].as_array().unwrap().len(), 1);
    assert_eq!(index_json["crates"][0]["name"], "custom_leaf");
    assert_eq!(
        index_json["entries"][0]["qualified_path"], "custom_leaf::is_valid_token",
        "{index_json:#}"
    );
    assert!(
        !index_json["entries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["fn_name"] == "cli_only_hash"),
        "binary-only crate submodule must never be indexed: {index_json:#}"
    );
}

#[test]
fn apply_edits_verify_auto_checks_downstream_workspace_members() {
    let root = TempRoot::new("ws-downstream-verify");
    let ws_dir = root.path().join("mini-ws");
    let target_dir = root.path().join("verify-target");

    write_file(
        &ws_dir.join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"crates/core\", \"crates/cli\"]\n",
    );
    write_file(
        &ws_dir.join("crates/core/Cargo.toml"),
        "[package]\nname = \"mini-core\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    let core_lib = "pub fn compute(a: usize, b: usize) -> usize {\n    a.wrapping_add(b)\n}\n";
    write_file(&ws_dir.join("crates/core/src/lib.rs"), core_lib);

    write_file(
        &ws_dir.join("crates/cli/Cargo.toml"),
        "[package]\nname = \"mini-cli\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nmini-core = { path = \"../core\" }\n",
    );
    write_file(
        &ws_dir.join("crates/cli/src/lib.rs"),
        "pub fn run() -> usize {\n    mini_core::compute(1, 2)\n}\n",
    );

    // Change `compute` arity in `crates/core`: `mini-core` alone still compiles,
    // but downstream member `mini-cli` fails to compile!
    let old_sig = "pub fn compute(a: usize, b: usize) -> usize";
    let start_byte = core_lib.find(old_sig).unwrap();
    let end_byte = start_byte + old_sig.len();
    let breaking_edits = vec![FileEdit {
        repo: "mini-ws".to_owned(),
        path: "crates/core/src/lib.rs".to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement: "pub fn compute(a: usize, b: usize, _c: usize) -> usize".to_owned(),
        description: "break downstream workspace member".to_owned(),
    }];
    let edits_path = root.path().join("breaking.json");
    write_file(
        &edits_path,
        &serde_json::to_string_pretty(&breaking_edits).unwrap(),
    );

    let output = run_vein(
        &[
            "--json",
            "--apply-edits",
            edits_path.to_str().unwrap(),
            "--verify-auto",
            ws_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(
        !output.status.success(),
        "downstream workspace failure must fail verification: {}",
        describe(&output)
    );
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(json["status"], "rolled-back", "{json:#}");
    assert_eq!(
        fs::read_to_string(ws_dir.join("crates/core/src/lib.rs")).unwrap(),
        core_lib
    );
}

#[test]
fn apply_edits_merges_dot_slash_alias_paths_without_clobbering() {
    let root = TempRoot::new("apply-edits-aliases");
    let crate_dir = root.path().join("alias-crate");
    let target_dir = root.path().join("verify-target");
    let lib_src = "pub fn first() -> usize {\n    1\n}\n\npub fn second() -> usize {\n    2\n}\n";
    write_file(&crate_dir.join("Cargo.toml"), CARGO_TOML);
    write_file(&crate_dir.join("src/lib.rs"), lib_src);

    let one_pos = lib_src.find("    1").unwrap();
    let two_pos = lib_src.find("    2").unwrap();
    let edits = vec![
        FileEdit {
            repo: "alias-crate".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: one_pos,
            end_byte: one_pos + "    1".len(),
            replacement: "    10".to_owned(),
            description: "edit via src/lib.rs".to_owned(),
        },
        FileEdit {
            repo: "alias-crate".to_owned(),
            path: "./src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: two_pos,
            end_byte: two_pos + "    2".len(),
            replacement: "    20".to_owned(),
            description: "edit via ./src/lib.rs".to_owned(),
        },
    ];
    let edits_path = root.path().join("alias-edits.json");
    write_file(&edits_path, &serde_json::to_string_pretty(&edits).unwrap());

    let output = run_vein(
        &[
            "--json",
            "--apply-edits",
            edits_path.to_str().unwrap(),
            "--verify-auto",
            crate_dir.to_str().unwrap(),
        ],
        &target_dir,
        None,
    );
    assert!(output.status.success(), "{}", describe(&output));
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(json["status"], "applied", "{json:#}");
    assert_eq!(json["files_touched"], serde_json::json!(["src/lib.rs"]));
    let updated = fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap();
    assert!(updated.contains("    10"), "{updated}");
    assert!(updated.contains("    20"), "{updated}");
}

#[test]
fn mcp_ambient_missing_fleet_index_continues_with_repos_while_explicit_errors() {
    use std::io::Write;
    use std::process::Stdio;

    let root = TempRoot::new("mcp-ambient-missing-fleet");
    let repo_dir = root.path().join("demo-repo");
    let missing_index = root.path().join("nonexistent-fleet-index.json");
    write_file(&repo_dir.join("Cargo.toml"), CARGO_TOML);
    write_file(&repo_dir.join("src/lib.rs"), SAME_FILE_EXACT);

    let req_ambient = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": "pub fn check_digest(bytes: &[u8], hex: &str) -> Result<usize, String> {\n    let mut acc = 0usize;\n    for b in bytes {\n        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));\n    }\n    if hex.is_empty() {\n        return Err(\"empty\".to_owned());\n    }\n    if acc == 0 {\n        return Err(\"zero\".to_owned());\n    }\n    Ok(acc.wrapping_add(hex.len()))\n}\n",
                "repos": [repo_dir.to_str().unwrap()],
                "min_tokens": 10
            }
        }
    });
    let req_explicit = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": "pub fn x() -> usize { 1 + 2 }",
                "repos": [repo_dir.to_str().unwrap()],
                "fleet_index": missing_index.to_str().unwrap(),
                "min_tokens": 4
            }
        }
    });

    let mut child = Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("mcp")
        .env("VEIN_FLEET_INDEX", &missing_index)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let stdin = child.stdin.as_mut().unwrap();
        writeln!(stdin, "{req_ambient}").unwrap();
        writeln!(stdin, "{req_explicit}").unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{}", describe(&output));
    let lines: Vec<&str> = std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .collect();
    assert_eq!(lines.len(), 2, "{}", describe(&output));

    let resp1: serde_json::Value = serde_json::from_str(lines[0]).unwrap();
    assert_eq!(resp1["result"]["isError"], false, "{resp1:#}");
    let body1: serde_json::Value =
        serde_json::from_str(resp1["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(body1["fleet_index_matches"], 0, "{body1:#}");
    assert!(
        body1["result_count"].as_u64().unwrap_or(0) >= 1,
        "{body1:#}"
    );

    let resp2: serde_json::Value = serde_json::from_str(lines[1]).unwrap();
    assert_eq!(resp2["result"]["isError"], true, "{resp2:#}");
}
