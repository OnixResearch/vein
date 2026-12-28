use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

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

const FILE_A_EXACT: &str = r#"pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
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

const FILE_B_EXACT: &str = r#"pub fn check_hash_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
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

const SENTINEL: &str = "// SENTINEL: hand-written module, excluded from scanning\n";

struct TempRoot(PathBuf);

impl TempRoot {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "vein-apply-safety-{label}-{}-{nanos}",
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

fn run_vein(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("--no-cache")
        .args(args)
        .output()
        .unwrap()
}

fn describe(output: &Output) -> String {
    format!(
        "status={} stdout={} stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn apply_refuses_to_clobber_existing_unscanned_extract_target() {
    let root = TempRoot::new("clobber");
    let crate_dir = root.path().join("multi-file-crate");
    let lib_orig = "pub mod a;\npub mod b;\n";
    write_file(&crate_dir.join("src/lib.rs"), lib_orig);
    write_file(&crate_dir.join("src/a.rs"), FILE_A_EXACT);
    write_file(&crate_dir.join("src/b.rs"), FILE_B_EXACT);
    let shared = crate_dir.join("src/vein_shared.rs");
    write_file(&shared, SENTINEL);

    let output = run_vein(&[
        "--json",
        "--extract",
        "--allow-additive",
        "--extract-to",
        "src/vein_shared.rs",
        "--exclude",
        "src/vein_shared.rs",
        "--apply",
        crate_dir.to_str().unwrap(),
    ]);
    assert!(output.status.success(), "{}", describe(&output));
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let outcomes = json["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 1, "{json:#}");
    assert_eq!(outcomes[0]["status"], "failed", "{json:#}");
    let error = outcomes[0]["error"].as_str().unwrap();
    assert!(error.contains("already exists"), "{error}");
    assert!(error.contains("vein_shared.rs"), "{error}");

    assert_eq!(fs::read_to_string(&shared).unwrap(), SENTINEL);
    assert_eq!(
        fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap(),
        lib_orig
    );
    assert_eq!(
        fs::read_to_string(crate_dir.join("src/a.rs")).unwrap(),
        FILE_A_EXACT
    );
    assert_eq!(
        fs::read_to_string(crate_dir.join("src/b.rs")).unwrap(),
        FILE_B_EXACT
    );
}

#[test]
fn rollback_failure_halts_with_nonzero_exit_and_names_unrestored_path() {
    let root = TempRoot::new("rollback-failed");
    let crate_dir = root.path().join("sabotaged-crate");
    let lib_path = crate_dir.join("src/lib.rs");
    write_file(&lib_path, SAME_FILE_EXACT);

    let output = run_vein(&[
        "--json",
        "--extract",
        "--apply",
        "--verify-cmd",
        "rm src/lib.rs && mkdir src/lib.rs && exit 1",
        crate_dir.to_str().unwrap(),
    ]);
    assert!(!output.status.success(), "{}", describe(&output));
    let lib_display = lib_path.display().to_string();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("rollback failed"), "{stderr}");
    assert!(stderr.contains(&lib_display), "{stderr}");

    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let outcome = &json["outcomes"][0];
    assert_eq!(outcome["status"], "rollback-failed", "{json:#}");
    assert_eq!(
        outcome["unrestored_paths"],
        serde_json::json!([lib_display]),
        "{json:#}"
    );
    assert!(lib_path.is_dir());
}

#[test]
fn nonexistent_repository_path_fails() {
    let root = TempRoot::new("missing");
    let missing = root.path().join("no-such-repo");
    let output = run_vein(&[missing.to_str().unwrap()]);
    assert!(!output.status.success(), "{}", describe(&output));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("does not exist"), "{stderr}");
    assert!(stderr.contains(missing.to_str().unwrap()), "{stderr}");
}

#[test]
fn repositories_with_the_same_basename_are_rejected() {
    let root = TempRoot::new("ambiguous");
    let first = root.path().join("a/demo");
    let second = root.path().join("b/demo");
    write_file(&first.join("src/lib.rs"), FILE_A_EXACT);
    write_file(&second.join("src/lib.rs"), FILE_B_EXACT);

    let output = run_vein(&[first.to_str().unwrap(), second.to_str().unwrap()]);
    assert!(!output.status.success(), "{}", describe(&output));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("ambiguous repository name `demo`"),
        "{stderr}"
    );
    assert!(stderr.contains(first.to_str().unwrap()), "{stderr}");
    assert!(stderr.contains(second.to_str().unwrap()), "{stderr}");
}
