use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const FN_ALPHA: &str = r#"
pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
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
"#;

const FN_BETA: &str = r#"
pub fn check_hash_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
    let mut total = 0usize;
    for byte in raw_data {
        total = total.wrapping_add((*byte as usize).wrapping_mul(31));
    }
    if target_digest.is_empty() {
        return Err("missing".to_owned());
    }
    if total == 0 {
        return Err("blank".to_owned());
    }
    Ok(total.wrapping_add(target_digest.len()))
}
"#;

const FN_OTHER: &str = r#"
pub fn parse_records_gamma(lines: &[&str], limit: usize) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for line in lines {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        out.push(trimmed.to_ascii_lowercase());
        if out.len() >= limit {
            break;
        }
    }
    if out.is_empty() {
        return Err("none".to_owned());
    }
    Ok(out)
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
            "vein-cli-test-{label}-{}-{nanos}",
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

fn run_vein_json(cwd: Option<&Path>, args: &[&str]) -> serde_json::Value {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_vein"));
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let output = cmd
        .args(["--json", "--no-cache"])
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "vein failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn single_repo_auto_enables_same_repo_and_dot_resolves_repo_name() {
    let root = TempRoot::new("single");
    let repo = root.path().join("my-solo-repo");
    write_file(&repo.join("src/a.rs"), FN_ALPHA);
    write_file(&repo.join("src/b.rs"), FN_BETA);

    let report = run_vein_json(Some(&repo), &["."]);
    let matches = report["matches"].as_array().unwrap();
    assert_eq!(matches.len(), 1);
    assert_eq!(matches[0]["left"]["repo"], "my-solo-repo");
    assert_eq!(matches[0]["right"]["repo"], "my-solo-repo");
    assert_eq!(matches[0]["exact_ast_match"], "literal-parameterized");

    let suppressed = run_vein_json(Some(&repo), &["--cross-repo-only", "."]);
    assert!(suppressed["matches"].as_array().unwrap().is_empty());
}

#[test]
fn multi_repo_defaults_to_cross_repo_only_and_supports_include_same_repo() {
    let root = TempRoot::new("multi");
    let repo_a = root.path().join("repo-a");
    let repo_b = root.path().join("repo-b");
    write_file(&repo_a.join("src/a.rs"), FN_ALPHA);
    write_file(&repo_a.join("src/b.rs"), FN_BETA);
    write_file(&repo_b.join("src/other.rs"), FN_OTHER);

    let a_str = repo_a.to_str().unwrap();
    let b_str = repo_b.to_str().unwrap();

    // Default with 2 repos skips intra-repo matches inside repo-a
    let cross_only = run_vein_json(None, &[a_str, b_str]);
    assert!(cross_only["matches"].as_array().unwrap().is_empty());

    // Explicit --include-same-repo surfaces the intra-repo match inside repo-a
    let with_same = run_vein_json(None, &["--include-same-repo", a_str, b_str]);
    let matches = with_same["matches"].as_array().unwrap();
    assert_eq!(matches.len(), 1);
    assert_eq!(matches[0]["left"]["repo"], "repo-a");
    assert_eq!(matches[0]["right"]["repo"], "repo-a");
}
