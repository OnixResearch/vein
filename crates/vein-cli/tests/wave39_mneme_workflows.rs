//! Wave 39 Slice B: Lattice workflow Mneme publishing & validation tests.
//!
//! 1. Validates `workflows/fleet-convergence.ncl`, `workflows/fleet-seam-audit.ncl`, and
//!    `workflows/semantic-platonic-audit.ncl` with `lattice import --check`.
//! 2. Verifies `mneme-publish` 6th-stage wiring, env defaults, provenance hashing, graceful
//!    skip, emit-only, and `mneme workspace commit` execution in `workflows/fleet-convergence.ncl`.
//! 3. Verifies `VEIN_MNEME_PREV_STATE` optional `--mneme-prev-state` wiring in
//!    `workflows/fleet-seam-audit.ncl` preserves backwards compatibility when unset.

use std::env;
use std::fs;
use std::os::unix::fs::PermissionsExt;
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
            "vein-w39-mneme-workflows-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn put_executable(&self, rel: &str, contents: &str) -> PathBuf {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, contents).unwrap();
        let mut perms = fs::metadata(&path).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&path, perms).unwrap();
        path
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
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
    env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join(".local/bin/lattice"))
        .filter(|p| p.is_file())
}

/// Extract the `m%" ... "%` shell script body for a named `shell_config <stage>` block.
fn extract_stage_script(workflow_text: &str, stage_ident: &str) -> String {
    let marker = format!("shell_config {stage_ident} ");
    let start_idx = workflow_text
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in workflow"));
    let rest = &workflow_text[start_idx..];
    let open = rest
        .find("m%\"")
        .unwrap_or_else(|| panic!("missing m%\" after `{marker}`"));
    let body_start = open + 3;
    let body_rest = &rest[body_start..];
    let close = body_rest
        .find("\"%")
        .unwrap_or_else(|| panic!("missing \"% closing `{marker}`"));
    body_rest[..close].to_owned()
}

#[test]
fn all_mneme_lattice_workflows_pass_import_check_and_wire_mneme_publish() {
    let root = repo_root();
    let fc_path = root.join("workflows/fleet-convergence.ncl");
    let fsa_path = root.join("workflows/fleet-seam-audit.ncl");
    let spa_path = root.join("workflows/semantic-platonic-audit.ncl");

    assert!(fc_path.is_file(), "missing {}", fc_path.display());
    assert!(fsa_path.is_file(), "missing {}", fsa_path.display());
    assert!(spa_path.is_file(), "missing {}", spa_path.display());

    let fc_text = fs::read_to_string(&fc_path).expect("read fleet-convergence.ncl");
    for expected in [
        "MNEME_BIN",
        "MNEME_VAULT",
        "MNEME_SCOPE",
        "project:onix-engineering",
        "MNEME_BASE_REV",
        "MNEME_IDEMPOTENCY_KEY",
        "mneme-publish",
        "chain octet_pr_gate mneme_publish",
        "mneme-epistemic.json",
        "mneme-provenance.json",
        "kamacite-evidence.json",
        "compiler-lab-audit.json",
        "workspace commit",
    ] {
        assert!(
            fc_text.contains(expected),
            "workflows/fleet-convergence.ncl missing `{expected}`"
        );
    }

    let fsa_text = fs::read_to_string(&fsa_path).expect("read fleet-seam-audit.ncl");
    for expected in ["VEIN_MNEME_PREV_STATE", "--mneme-prev-state", "emit-mneme"] {
        assert!(
            fsa_text.contains(expected),
            "workflows/fleet-seam-audit.ncl missing `{expected}`"
        );
    }

    let Some(lattice) = find_lattice_bin() else {
        return;
    };

    let scratch = ScratchDir::new("lattice-import-check");
    for (path, workflow_name, expected_name, expected_nodes, expected_edges) in [
        (
            &fc_path,
            "fleet-convergence",
            "name: fleet-convergence",
            "nodes: 6",
            "edges: 5",
        ),
        (
            &fsa_path,
            "fleet-seam-audit",
            "name: fleet-seam-audit",
            "nodes: 11",
            "edges: 10",
        ),
        (
            &spa_path,
            "semantic-platonic-audit",
            "name: semantic-platonic-audit",
            "nodes: 4",
            "edges: 3",
        ),
    ] {
        let import_out = Command::new(&lattice)
            .arg("--data-dir")
            .arg(&scratch.0)
            .arg("import")
            .arg(path)
            .output()
            .expect("run lattice import");
        assert!(
            import_out.status.success(),
            "lattice import failed for {}:\nstdout: {}\nstderr: {}",
            path.display(),
            String::from_utf8_lossy(&import_out.stdout),
            String::from_utf8_lossy(&import_out.stderr)
        );
        let show_out = Command::new(&lattice)
            .arg("--data-dir")
            .arg(&scratch.0)
            .args(["workflow", "show", workflow_name])
            .output()
            .expect("run lattice workflow show");
        assert!(
            show_out.status.success(),
            "lattice workflow show failed for {}:\nstdout: {}\nstderr: {}",
            workflow_name,
            String::from_utf8_lossy(&show_out.stdout),
            String::from_utf8_lossy(&show_out.stderr)
        );
        let stdout = String::from_utf8_lossy(&show_out.stdout);
        assert!(stdout.contains("workflow_revision: blake3:"), "{stdout}");
        assert!(stdout.contains(expected_name), "{stdout}");
        assert!(stdout.contains(expected_nodes), "{stdout}");
        assert!(stdout.contains(expected_edges), "{stdout}");
    }
}

#[test]
fn fleet_convergence_mneme_publish_skips_emits_and_commits_cleanly() {
    let root = repo_root();
    let fc_text =
        fs::read_to_string(root.join("workflows/fleet-convergence.ncl")).expect("read workflow");
    let script = extract_stage_script(&fc_text, "mneme_publish");

    // 1. Graceful skip when $VEIN_OUT has no convergence artifacts.
    let skip_dir = ScratchDir::new("mneme-skip");
    let skip_out = skip_dir.0.join("out");
    let skip_res = Command::new("sh")
        .arg("-c")
        .arg(&script)
        .env("VEIN_OUT", &skip_out)
        .env("VEIN_REPOS", ".")
        .env("VEIN_BIN", "vein")
        .env("MNEME_BIN", "mneme")
        .env("MNEME_VAULT", "")
        .env("MNEME_SCOPE", "project:onix-engineering")
        .env("MNEME_BASE_REV", "")
        .env("MNEME_IDEMPOTENCY_KEY", "test-key")
        .output()
        .expect("run mneme_publish skip");
    assert!(
        skip_res.status.success(),
        "skip failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&skip_res.stdout),
        String::from_utf8_lossy(&skip_res.stderr)
    );
    assert!(
        String::from_utf8_lossy(&skip_res.stdout).contains("mneme_publish=skipped"),
        "expected mneme_publish=skipped, got: {}",
        String::from_utf8_lossy(&skip_res.stdout)
    );

    // 2. Emit-only & commit paths with mock vein + mock mneme.
    let work = ScratchDir::new("mneme-commit");
    let out_dir = work.0.join("out");
    let vault_dir = work.0.join("vault");
    fs::create_dir_all(&out_dir).unwrap();
    fs::create_dir_all(&vault_dir).unwrap();
    fs::write(
        out_dir.join("consolidate.json"),
        "{\"mode\":\"consolidate\"}\n",
    )
    .unwrap();
    fs::write(
        out_dir.join("kamacite-evidence.json"),
        "{\"receipt\":\"ok\"}\n",
    )
    .unwrap();
    fs::write(
        out_dir.join("compiler-lab-audit.json"),
        "{\"passed\":true}\n",
    )
    .unwrap();

    let vein_args_log = work.0.join("vein-args.log");
    let mneme_args_log = work.0.join("mneme-args.log");
    let mock_vein = work.put_executable(
        "bin/mock-vein",
        &format!(
            "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$*\" > \"{}\"\nOUT=\"\"\nwhile [ \"$#\" -gt 0 ]; do\n  if [ \"$1\" = \"--emit-mneme\" ]; then\n    shift\n    OUT=\"$1\"\n  fi\n  shift\ndone\nprintf '{{\"command\":\"mneme.workspace-command\",\"kamacite\":\"%s\",\"audit\":\"%s\"}}\\n' \"${{VEIN_KAMACITE_RECEIPT_BLAKE3:-}}\" \"${{VEIN_COMPILER_LAB_AUDIT_BLAKE3:-}}\" > \"$OUT\"\n",
            vein_args_log.display()
        ),
    );
    let mock_mneme = work.put_executable(
        "bin/mock-mneme",
        &format!(
            "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$*\" > \"{}\"\nprintf '{{\"committed\":true}}\\n'\n",
            mneme_args_log.display()
        ),
    );

    // 2a. Emit-only (MNEME_VAULT="").
    let emit_res = Command::new("sh")
        .arg("-c")
        .arg(&script)
        .env("VEIN_OUT", &out_dir)
        .env("VEIN_REPOS", &work.0)
        .env("VEIN_BIN", &mock_vein)
        .env("VEIN_BASE_REV", "")
        .env("VEIN_RESPECT_KILN_CLAIMS", "1")
        .env("MNEME_BIN", &mock_mneme)
        .env("MNEME_VAULT", "")
        .env("MNEME_SCOPE", "project:onix-engineering")
        .env("MNEME_BASE_REV", "deadbeef")
        .env("MNEME_IDEMPOTENCY_KEY", "w39-test")
        .output()
        .expect("run mneme_publish emit-only");
    assert!(
        emit_res.status.success(),
        "emit-only failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&emit_res.stdout),
        String::from_utf8_lossy(&emit_res.stderr)
    );
    assert!(
        String::from_utf8_lossy(&emit_res.stdout).contains("mneme_publish=emitted:"),
        "expected mneme_publish=emitted:, got: {}",
        String::from_utf8_lossy(&emit_res.stdout)
    );
    assert!(
        !mneme_args_log.exists(),
        "mneme must not run when MNEME_VAULT is empty"
    );

    let prov: Value = serde_json::from_str(
        &fs::read_to_string(out_dir.join("mneme-provenance.json")).expect("read provenance"),
    )
    .expect("parse mneme-provenance.json");
    assert!(
        !prov["kamacite_receipt_blake3"]
            .as_str()
            .unwrap_or("")
            .is_empty(),
        "expected non-empty kamacite_receipt_blake3: {prov:#}"
    );
    assert!(
        !prov["compiler_lab_audit_blake3"]
            .as_str()
            .unwrap_or("")
            .is_empty(),
        "expected non-empty compiler_lab_audit_blake3: {prov:#}"
    );

    // 2b. Commit into MNEME_VAULT via `mneme workspace commit`.
    let commit_res = Command::new("sh")
        .arg("-c")
        .arg(&script)
        .env("VEIN_OUT", &out_dir)
        .env("VEIN_REPOS", &work.0)
        .env("VEIN_BIN", &mock_vein)
        .env("VEIN_BASE_REV", "")
        .env("VEIN_RESPECT_KILN_CLAIMS", "1")
        .env("MNEME_BIN", &mock_mneme)
        .env("MNEME_VAULT", &vault_dir)
        .env("MNEME_SCOPE", "project:onix-engineering")
        .env("MNEME_BASE_REV", "deadbeef")
        .env("MNEME_IDEMPOTENCY_KEY", "w39-test")
        .output()
        .expect("run mneme_publish commit");
    assert!(
        commit_res.status.success(),
        "commit failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&commit_res.stdout),
        String::from_utf8_lossy(&commit_res.stderr)
    );
    assert!(
        String::from_utf8_lossy(&commit_res.stdout).contains("mneme_publish=committed:"),
        "expected mneme_publish=committed:, got: {}",
        String::from_utf8_lossy(&commit_res.stdout)
    );
    let mneme_args = fs::read_to_string(&mneme_args_log).expect("read mneme args");
    assert!(
        mneme_args.starts_with("workspace commit "),
        "expected `mneme workspace commit ...`, got: `{mneme_args}`"
    );
    assert!(
        mneme_args.contains(&vault_dir.display().to_string()),
        "expected vault path in mneme args: `{mneme_args}`"
    );
    assert!(
        mneme_args.contains("mneme-epistemic.json"),
        "expected mneme-epistemic.json in mneme args: `{mneme_args}`"
    );
}

#[test]
fn fleet_seam_audit_emit_mneme_passes_prev_state_only_when_configured() {
    let root = repo_root();
    let fsa_text =
        fs::read_to_string(root.join("workflows/fleet-seam-audit.ncl")).expect("read workflow");
    let raw_script = extract_stage_script(&fsa_text, "emit_mneme");
    // Substitute the Nickel `%{scan_flags}` interpolation as `fleet-seam-audit.ncl` defines it.
    let script = raw_script.replace("%{scan_flags}", "--blocks --lang all");

    let work = ScratchDir::new("fsa-emit-mneme");
    let out_dir = work.0.join("out");
    let args_log = work.0.join("vein-args.log");
    let mock_vein = work.put_executable(
        "bin/mock-vein",
        &format!(
            "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$*\" > \"{}\"\n",
            args_log.display()
        ),
    );

    // 1. Default (VEIN_MNEME_PREV_STATE=""): no `--mneme-prev-state`.
    let default_res = Command::new("sh")
        .arg("-c")
        .arg(&script)
        .env("VEIN_BIN", &mock_vein)
        .env("VEIN_REPOS", &work.0)
        .env("VEIN_OUT", &out_dir)
        .env("VEIN_BASE_REV", "")
        .env("VEIN_IDEMPOTENCY_KEY", "vein-fleet-seam-audit")
        .env("VEIN_MNEME_PREV_STATE", "")
        .output()
        .expect("run emit_mneme default");
    assert!(
        default_res.status.success(),
        "default emit_mneme failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&default_res.stdout),
        String::from_utf8_lossy(&default_res.stderr)
    );
    let default_args = fs::read_to_string(&args_log).expect("read default args");
    assert!(
        !default_args.contains("--mneme-prev-state"),
        "default invocation must not pass --mneme-prev-state: `{default_args}`"
    );

    // 2. Configured (VEIN_MNEME_PREV_STATE set): passes `--mneme-prev-state`.
    let state_path = out_dir.join("mneme-state.json");
    let prev_res = Command::new("sh")
        .arg("-c")
        .arg(&script)
        .env("VEIN_BIN", &mock_vein)
        .env("VEIN_REPOS", &work.0)
        .env("VEIN_OUT", &out_dir)
        .env("VEIN_BASE_REV", "")
        .env("VEIN_IDEMPOTENCY_KEY", "vein-fleet-seam-audit")
        .env("VEIN_MNEME_PREV_STATE", &state_path)
        .output()
        .expect("run emit_mneme with prev state");
    assert!(
        prev_res.status.success(),
        "stateful emit_mneme failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&prev_res.stdout),
        String::from_utf8_lossy(&prev_res.stderr)
    );
    let prev_args = fs::read_to_string(&args_log).expect("read prev args");
    assert!(
        prev_args.contains(&format!("--mneme-prev-state {}", state_path.display())),
        "expected --mneme-prev-state <PATH>, got: `{prev_args}`"
    );
}
