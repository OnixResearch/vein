//! Thin CLI adapter for `--respect-kiln-claims`: queries active Kiln claims via
//! `kiln-fleet claims` and converts claimed paths on the scanned repositories into
//! `WalkOptions` exclude globs so `vein` never edits or touches scopes owned by peer agents.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

/// Normalize a GitHub/git remote URL (`git@github.com:Org/Repo.git`,
/// `https://github.com/Org/Repo.git`, etc.) into lowercase `owner/repo`.
pub(crate) fn parse_git_remote_slug(url: &str) -> Option<String> {
    let trimmed = url.trim().trim_end_matches('/').trim_end_matches(".git");
    let path_part = if let Some((_, rest)) = trimmed.split_once("://") {
        let (_, after_host) = rest.split_once('/')?;
        after_host
    } else if let Some((_, rest)) = trimmed.split_once(':') {
        rest
    } else {
        return None;
    };
    let mut segs = path_part.split('/').filter(|s| !s.is_empty());
    let owner = segs.next()?;
    let repo = segs.next()?;
    Some(format!(
        "{}/{}",
        owner.to_ascii_lowercase(),
        repo.to_ascii_lowercase()
    ))
}

fn infer_repo_slugs(repo_dir: &Path) -> BTreeSet<String> {
    let mut slugs = BTreeSet::new();
    if let Ok(out) = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(["remote", "get-url", "origin"])
        .output()
        && out.status.success()
    {
        let url = String::from_utf8_lossy(&out.stdout);
        if let Some(slug) = parse_git_remote_slug(&url) {
            slugs.insert(slug);
            return slugs;
        }
    }
    if let Some(name) = repo_dir.file_name().and_then(|n| n.to_str()) {
        slugs.insert(name.to_ascii_lowercase());
    }
    slugs
}

fn repo_matches_slugs(claim_repo: &str, repo_slugs: &BTreeSet<String>) -> bool {
    let lower = claim_repo.trim().to_ascii_lowercase();
    if repo_slugs.contains(&lower) {
        return true;
    }
    if let Some((_, repo_only)) = lower.split_once('/')
        && repo_slugs.contains(repo_only)
    {
        return true;
    }
    false
}

fn push_scope_path_excludes(raw_path: &str, out: &mut BTreeSet<String>) -> Result<(), String> {
    let trimmed = raw_path
        .trim()
        .trim_start_matches("./")
        .trim_end_matches('/');
    if trimmed.is_empty() {
        return Ok(());
    }
    if trimmed == "." {
        return Err(
            "an active peer Kiln claim holds whole-repo `.` on the target repository; refusing to proceed under --respect-kiln-claims"
                .to_owned(),
        );
    }
    out.insert(trimmed.to_owned());
    let has_file_ext = trimmed
        .rsplit('/')
        .next()
        .is_some_and(|leaf| leaf.contains('.') && !leaf.starts_with('.'));
    if !has_file_ext {
        out.insert(format!("{trimmed}/**"));
    }
    Ok(())
}

/// Pure parser for `kiln-fleet claims` JSON output: extracts deterministic exclude globs
/// for every open claim targeting any repo in `repo_slugs` (ignoring claims owned by
/// `ignore_session`).
pub(crate) fn parse_kiln_claims_excludes(
    claims_json: &str,
    repo_slugs: &BTreeSet<String>,
    ignore_session: Option<&str>,
) -> Result<Vec<String>, String> {
    let root: Value = serde_json::from_str(claims_json)
        .map_err(|e| format!("invalid JSON from `kiln-fleet claims`: {e}"))?;
    let claims = root
        .get("claims")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing `claims` array in `kiln-fleet claims` output".to_owned())?;

    let mut excludes = BTreeSet::new();
    for claim in claims {
        let is_open = claim.get("state").and_then(Value::as_str) == Some("open");
        if !is_open {
            continue;
        }
        if let Some(own_sess) = ignore_session
            && claim
                .get("holder")
                .and_then(|h| h.get("session"))
                .and_then(Value::as_str)
                == Some(own_sess)
        {
            continue;
        }

        let mut scopes = Vec::new();
        if let Some(primary) = claim.get("scope") {
            scopes.push(primary);
        }
        if let Some(extras) = claim.get("extra_scopes").and_then(Value::as_array) {
            scopes.extend(extras.iter());
        }

        for scope in scopes {
            let Some(repo) = scope
                .get("target")
                .and_then(|t| t.get("repository"))
                .and_then(Value::as_str)
            else {
                continue;
            };
            if !repo_matches_slugs(repo, repo_slugs) {
                continue;
            }
            if let Some(path) = scope
                .get("path")
                .and_then(|p| p.get("path"))
                .and_then(Value::as_str)
            {
                push_scope_path_excludes(path, &mut excludes)?;
            }
        }
    }

    Ok(excludes.into_iter().collect())
}

/// Query active Kiln claims via `kiln-fleet claims` and return exclude globs covering every
/// peer-claimed scope in `repo_dirs`.
pub(crate) fn resolve_kiln_claim_excludes(
    repo_dirs: &[PathBuf],
    ignore_session: Option<&str>,
) -> Result<Vec<String>, String> {
    let mut repo_slugs = BTreeSet::new();
    for dir in repo_dirs {
        repo_slugs.extend(infer_repo_slugs(dir));
    }
    let output = Command::new("kiln-fleet")
        .arg("claims")
        .output()
        .map_err(|e| format!("failed to run `kiln-fleet claims` for --respect-kiln-claims: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "`kiln-fleet claims` failed ({}): {}",
            output.status,
            stderr.trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    parse_kiln_claims_excludes(&stdout, &repo_slugs, ignore_session)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_git_remote_urls_into_lowercase_owner_repo() {
        assert_eq!(
            parse_git_remote_slug("git@github.com:OnixResearch/mantle.git").as_deref(),
            Some("onixresearch/mantle")
        );
        assert_eq!(
            parse_git_remote_slug("https://github.com/OnixResearch/vein/").as_deref(),
            Some("onixresearch/vein")
        );
    }

    #[test]
    fn parses_open_peer_claims_and_skips_own_session_and_released_claims() {
        let payload = r#"{
          "claims": [
            {
              "state": "open",
              "holder": { "session": "peer-1" },
              "scope": { "target": { "repository": "onixresearch/mantle" }, "path": { "path": "crates/crunch-rust-cache-core" } },
              "extra_scopes": [
                { "target": { "repository": "onixresearch/mantle" }, "path": { "path": "crates/crunch-rustc-wrapper/src/lib.rs" } }
              ]
            },
            {
              "state": "open",
              "holder": { "session": "my-session" },
              "scope": { "target": { "repository": "onixresearch/mantle" }, "path": { "path": "crates/mine" } }
            },
            {
              "state": { "released": { "at_ms": 1 } },
              "holder": { "session": "peer-2" },
              "scope": { "target": { "repository": "onixresearch/mantle" }, "path": { "path": "crates/old" } }
            }
          ]
        }"#;
        let slugs = BTreeSet::from(["onixresearch/mantle".to_owned()]);
        let excludes = parse_kiln_claims_excludes(payload, &slugs, Some("my-session")).unwrap();
        assert_eq!(
            excludes,
            vec![
                "crates/crunch-rust-cache-core".to_owned(),
                "crates/crunch-rust-cache-core/**".to_owned(),
                "crates/crunch-rustc-wrapper/src/lib.rs".to_owned(),
            ]
        );
    }

    #[test]
    fn refuses_whole_repo_dot_claim() {
        let payload = r#"{
          "claims": [
            {
              "state": "open",
              "holder": { "session": "peer-1" },
              "scope": { "target": { "repository": "onixresearch/mantle" }, "path": { "path": "." } }
            }
          ]
        }"#;
        let slugs = BTreeSet::from(["onixresearch/mantle".to_owned()]);
        let err = parse_kiln_claims_excludes(payload, &slugs, None).unwrap_err();
        assert!(err.contains("whole-repo `.`"), "{err}");
    }
}
