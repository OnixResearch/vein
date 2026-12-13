//! Ecosystem dependency resolution for multi-repo seam scanning (Cargo and Nix flakes).
//!
//! Resolves direct, transitive, or owned-org dependencies of first-party repositories
//! without mutating lockfiles (`--locked` whenever `Cargo.lock` exists, `--no-write-lock-file`
//! for Nix) and enforces strict directory/symlink safety bounds on every resolved root.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsString;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use serde_json::Value;
use vein_core::SourceLanguage;

/// Maximum size of a checked-in `build-plan.json` file we will read into memory (64 MiB).
const MAX_BUILD_PLAN_BYTES: u64 = 64 * 1024 * 1024;
/// Maximum hops when resolving `flake.lock` `follows` indirections.
const MAX_FLAKE_FOLLOWS_DEPTH: usize = 16;

/// Which dependencies of the scanned repositories should be resolved and indexed.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepsMode {
    #[default]
    None,
    Direct,
    Transitive,
    Owned,
}

/// Parse a CLI/config dependency mode (`none`, `direct`, `transitive`, `owned`).
pub fn parse_deps_mode(raw: &str) -> Result<DepsMode, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "none" => Ok(DepsMode::None),
        "direct" => Ok(DepsMode::Direct),
        "transitive" => Ok(DepsMode::Transitive),
        "owned" => Ok(DepsMode::Owned),
        other => Err(format!(
            "unknown dependency mode `{other}` (expected none, direct, transitive, or owned)"
        )),
    }
}

/// Package ecosystem a resolved dependency came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepEcosystem {
    Cargo,
    Nix,
    Lake,
}

/// Dependency depth relative to first-party repositories.
///
/// Ordered so `OwnedFirstParty > Direct > Transitive`; merging two references to the same
/// package upgrades its depth with `DepDepth::max`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepDepth {
    Transitive,
    Direct,
    OwnedFirstParty,
}

/// One resolved, deduplicated dependency crate or flake input on disk.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedDep {
    /// Canonical stable identifier (`dep:cargo:<name>@<version>`,
    /// `dep:nix:<name>@<short-rev>`, or the owned package name when promoted to
    /// [`DepDepth::OwnedFirstParty`]).
    pub repo_id: String,
    pub package_name: String,
    pub version: Option<String>,
    pub ecosystem: DepEcosystem,
    pub depth: DepDepth,
    /// Verified existing, non-symlink canonical directory on disk.
    pub root_dir: PathBuf,
    /// Stable immutable package fingerprint, e.g. `cargo:<name>@<version>:<source_hash>`.
    pub cache_key: String,
    /// First-party repository names that depend on this package.
    pub used_by: BTreeSet<String>,
}

/// Output of [`resolve_dependencies`]: deduplicated dependencies, captured Cargo/unit2nix
/// metadata for `UnitGraph` construction, and any non-fatal resolution warnings.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ResolvedDepSet {
    /// Deduplicated dependencies sorted deterministically by `repo_id`.
    pub deps: Vec<ResolvedDep>,
    /// `(repo_name, raw_cargo_metadata_json)` pairs sorted by `repo_name`.
    pub cargo_metadata_json: Vec<(String, String)>,
    /// `(repo_name, raw_build_plan_json)` pairs for repos with checked-in unit2nix v2 plans.
    pub unit2nix_plans: Vec<(String, String)>,
    /// Non-fatal skips (missing offline cache, unavailable `nix`, unrealized store path, etc.).
    pub warnings: Vec<String>,
}

/// Configuration for [`resolve_dependencies`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DepResolveOptions {
    pub mode: DepsMode,
    pub offline: bool,
    /// When `true`, ALWAYS pass `--locked` to `cargo metadata` (even if `Cargo.lock` is
    /// absent) so strictly read-only callers such as `vein mcp` can never create or mutate
    /// `Cargo.lock`.
    pub require_locked: bool,
    /// Organization/owner names whose git or local-path dependencies are promoted to
    /// [`DepDepth::OwnedFirstParty`] (matched case-insensitively on URL owner or path segment).
    pub owned_orgs: Vec<String>,
    pub languages: BTreeSet<SourceLanguage>,
}

impl Default for DepResolveOptions {
    fn default() -> Self {
        Self {
            mode: DepsMode::None,
            offline: false,
            require_locked: false,
            owned_orgs: Vec::new(),
            languages: BTreeSet::from([SourceLanguage::Rust]),
        }
    }
}

/// Parsed Cargo package source kind (following `unit2nix/src/source.rs` exact matching).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CargoSourceKind {
    CratesIo,
    Registry(String),
    Git {
        url: String,
        rev: String,
        sub_dir: Option<String>,
    },
    LocalPath,
}

/// One parsed entry from a Nix `flake.lock` file before store-path resolution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlakeLockInput {
    pub input_name: String,
    pub node_key: String,
    pub package_name: String,
    pub version: Option<String>,
    pub nar_hash: Option<String>,
    pub owner: Option<String>,
    pub url: Option<String>,
    pub depth: DepDepth,
    pub cache_key: String,
}

/// Length-framed BLAKE3 helper so cache-key hashes can never collide across field boundaries.
fn hash_framed(fields: &[(&[u8], &[u8])]) -> String {
    let mut hasher = blake3::Hasher::new();
    for (tag, value) in fields {
        hasher.update(&(tag.len() as u64).to_le_bytes());
        hasher.update(tag);
        hasher.update(&(value.len() as u64).to_le_bytes());
        hasher.update(value);
    }
    hasher.finalize().to_hex().to_string()
}

fn short_hash(fields: &[(&[u8], &[u8])]) -> String {
    hash_framed(fields)[..16].to_owned()
}

/// Resolve the Cargo executable, respecting `$CARGO` (matching `unit2nix/src/cargo.rs`).
fn cargo_program() -> OsString {
    std::env::var_os("CARGO")
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| OsString::from("cargo"))
}

/// Normalize SSH git URLs (`git@host:org/repo.git`, `ssh://git@host/org/repo.git`) to
/// `https://host/org/repo.git` so owner/repo extraction is uniform.
pub fn normalize_git_url(url: &str) -> String {
    if let Some(rest) = url.strip_prefix("git@")
        && let Some((host, path)) = rest.split_once(':')
    {
        return format!("https://{host}/{path}");
    }
    if let Some(rest) = url.strip_prefix("ssh://git@") {
        return format!("https://{rest}");
    }
    url.to_owned()
}

/// Extract `(owner, repo)` from a git/repository URL (HTTPS, SSH, or SCP-style).
fn extract_url_owner_repo(url: &str) -> Option<(String, String)> {
    let normalized = normalize_git_url(url);
    let without_fragment = normalized.split('#').next().unwrap_or(&normalized);
    let without_query = without_fragment
        .split('?')
        .next()
        .unwrap_or(without_fragment);
    let after_scheme = without_query.split_once("://").map(|(_, rest)| rest)?;
    let mut segments = after_scheme.split('/').filter(|s| !s.is_empty());
    let _host = segments.next()?;
    let owner = segments.next()?;
    let repo = segments.next()?;
    let repo = repo.strip_suffix(".git").unwrap_or(repo);
    if owner.is_empty() || repo.is_empty() {
        return None;
    }
    Some((owner.to_owned(), repo.to_owned()))
}

fn matches_owned_org(owner: &str, owned_orgs: &[String]) -> bool {
    !owner.is_empty()
        && owned_orgs
            .iter()
            .any(|org| !org.is_empty() && org.eq_ignore_ascii_case(owner))
}

fn url_matches_owned_org(url: &str, owned_orgs: &[String]) -> bool {
    extract_url_owner_repo(url).is_some_and(|(owner, _)| matches_owned_org(&owner, owned_orgs))
}

fn path_matches_owned_org(path: &Path, owned_orgs: &[String]) -> bool {
    if owned_orgs.is_empty() {
        return false;
    }
    path.components().any(|comp| match comp {
        Component::Normal(seg) => seg
            .to_str()
            .is_some_and(|s| matches_owned_org(s, owned_orgs)),
        _ => false,
    })
}

/// Compute the subdirectory of a crate within a Cargo git checkout
/// (`.../checkouts/<name>/<hash>/<sub_dir>/Cargo.toml`).
pub fn compute_git_subdir(manifest_path: &str) -> Option<String> {
    let parts: Vec<&str> = manifest_path.split(['/', '\\']).collect();
    let checkout_idx = parts.iter().position(|&p| p == "checkouts")?;
    let root_idx = checkout_idx + 3;
    if root_idx >= parts.len() {
        return None;
    }
    let end_idx = parts.len() - 1;
    if parts[end_idx] != "Cargo.toml" || end_idx <= root_idx {
        return None;
    }
    let sub = parts[root_idx..end_idx].join("/");
    (!sub.is_empty()).then_some(sub)
}

/// Parse a Cargo metadata `source` field into [`CargoSourceKind`].
///
/// Matches crates.io sources strictly (`registry+https://github.com/rust-lang/crates.io-index`
/// or `sparse+https://index.crates.io/`), never by substring, and distinguishes `git+URL#rev`
/// metadata source strings cleanly.
pub fn parse_cargo_source(
    source: Option<&str>,
    manifest_path: &str,
) -> Result<CargoSourceKind, String> {
    let Some(raw) = source else {
        return Ok(CargoSourceKind::LocalPath);
    };
    match raw {
        "registry+https://github.com/rust-lang/crates.io-index"
        | "sparse+https://index.crates.io/" => Ok(CargoSourceKind::CratesIo),
        s if s.starts_with("git+") => {
            let without_prefix = s.strip_prefix("git+").unwrap_or(s);
            let (url_part, fragment) = without_prefix
                .rsplit_once('#')
                .ok_or_else(|| format!("malformed git source URL `{s}`"))?;
            let (base_url, _query) = url_part.split_once('?').unwrap_or((url_part, ""));
            if base_url.is_empty() || fragment.is_empty() {
                return Err(format!("malformed git source URL `{s}`"));
            }
            Ok(CargoSourceKind::Git {
                url: base_url.to_owned(),
                rev: fragment.to_owned(),
                sub_dir: compute_git_subdir(manifest_path),
            })
        }
        s => {
            let index = s
                .strip_prefix("registry+")
                .or_else(|| s.strip_prefix("sparse+"))
                .filter(|idx| !idx.is_empty())
                .ok_or_else(|| format!("unknown Cargo source `{s}`"))?;
            Ok(CargoSourceKind::Registry(index.to_owned()))
        }
    }
}

fn include_for_mode(mode: DepsMode, depth: DepDepth) -> bool {
    match mode {
        DepsMode::None => false,
        DepsMode::Direct => matches!(depth, DepDepth::Direct | DepDepth::OwnedFirstParty),
        DepsMode::Transitive => true,
        DepsMode::Owned => depth == DepDepth::OwnedFirstParty,
    }
}

fn cargo_cache_key(name: &str, version: &str, source: &CargoSourceKind, root_dir: &Path) -> String {
    let tag = match source {
        CargoSourceKind::CratesIo => short_hash(&[(b"src", b"crates.io")]),
        CargoSourceKind::Registry(index) => {
            short_hash(&[(b"src", b"registry"), (b"index", index.as_bytes())])
        }
        CargoSourceKind::Git { url, rev, sub_dir } => {
            let sub = sub_dir.as_deref().unwrap_or("");
            short_hash(&[
                (b"src", b"git"),
                (b"url", url.as_bytes()),
                (b"rev", rev.as_bytes()),
                (b"sub", sub.as_bytes()),
            ])
        }
        CargoSourceKind::LocalPath => {
            let path_str = root_dir.to_string_lossy();
            format!(
                "path-{}",
                short_hash(&[(b"src", b"local"), (b"path", path_str.as_bytes())])
            )
        }
    };
    format!("cargo:{name}@{version}:{tag}")
}

fn is_under_any_root(candidate: &Path, roots: &[PathBuf]) -> bool {
    roots.iter().any(|root| candidate.starts_with(root))
}

/// Extract non-dev dependency package IDs from a `resolve.nodes` entry.
///
/// Prefers `deps` (with `dep_kinds`) when present so `dev`-only dependencies do not pull
/// test-only crates into runtime dependency scans; falls back to `dependencies` when `deps`
/// is absent (e.g. minimal fixtures).
fn resolve_node_dep_ids(node: &Value) -> Vec<String> {
    if let Some(deps) = node.get("deps").and_then(Value::as_array) {
        let mut out = Vec::new();
        for dep in deps {
            let Some(pkg) = dep.get("pkg").and_then(Value::as_str) else {
                continue;
            };
            let include = match dep.get("dep_kinds").and_then(Value::as_array) {
                Some(kinds) if !kinds.is_empty() => kinds.iter().any(|k| {
                    let kind = k.get("kind");
                    kind.is_none()
                        || kind.is_some_and(Value::is_null)
                        || kind.and_then(Value::as_str) == Some("build")
                }),
                _ => true,
            };
            if include {
                out.push(pkg.to_owned());
            }
        }
        return out;
    }
    node.get("dependencies")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default()
}

/// Pure parser for `cargo metadata --format-version 1` JSON.
///
/// Does not touch the filesystem so unit tests can verify direct/transitive classification,
/// first-party exclusion, owned-org detection, and mode filtering deterministically.
/// [`resolve_dependencies`] performs on-disk verification and canonicalization on top.
pub fn parse_cargo_metadata_deps(
    repo_name: &str,
    metadata_json: &str,
    first_party_roots: &[PathBuf],
    opts: &DepResolveOptions,
) -> Result<Vec<ResolvedDep>, String> {
    if opts.mode == DepsMode::None {
        return Ok(Vec::new());
    }
    let value: Value = serde_json::from_str(metadata_json)
        .map_err(|e| format!("failed to parse cargo metadata JSON for `{repo_name}`: {e}"))?;
    let packages = value
        .get("packages")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("cargo metadata for `{repo_name}` missing `packages` array"))?;

    let workspace_members: BTreeSet<String> = value
        .get("workspace_members")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();

    // Build resolve graph (opaque package id -> non-dev dep package ids).
    let mut adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let has_resolve = value
        .get("resolve")
        .and_then(|r| r.get("nodes"))
        .and_then(Value::as_array)
        .is_some();
    if let Some(nodes) = value
        .get("resolve")
        .and_then(|r| r.get("nodes"))
        .and_then(Value::as_array)
    {
        for node in nodes {
            if let Some(id) = node.get("id").and_then(Value::as_str) {
                adj.insert(id.to_owned(), resolve_node_dep_ids(node));
            }
        }
    }

    let mut direct_ids: BTreeSet<String> = BTreeSet::new();
    for member in &workspace_members {
        if let Some(deps) = adj.get(member) {
            for dep_id in deps {
                if !workspace_members.contains(dep_id) {
                    direct_ids.insert(dep_id.clone());
                }
            }
        }
    }

    let mut transitive_ids: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = direct_ids.iter().cloned().collect();
    while let Some(curr) = queue.pop_front() {
        if let Some(deps) = adj.get(&curr) {
            for dep_id in deps {
                if !workspace_members.contains(dep_id)
                    && !direct_ids.contains(dep_id)
                    && transitive_ids.insert(dep_id.clone())
                {
                    queue.push_back(dep_id.clone());
                }
            }
        }
    }

    let mut out = Vec::new();
    for pkg in packages {
        let Some(id) = pkg.get("id").and_then(Value::as_str) else {
            continue;
        };
        if workspace_members.contains(id) {
            continue;
        }
        let Some(name) = pkg.get("name").and_then(Value::as_str) else {
            continue;
        };
        let Some(version) = pkg.get("version").and_then(Value::as_str) else {
            continue;
        };
        let Some(manifest_str) = pkg.get("manifest_path").and_then(Value::as_str) else {
            continue;
        };
        let manifest_path = Path::new(manifest_str);
        let Some(root_dir) = manifest_path.parent() else {
            continue;
        };
        if is_under_any_root(root_dir, first_party_roots) {
            continue;
        }

        let base_depth = if has_resolve {
            if direct_ids.contains(id) {
                DepDepth::Direct
            } else if transitive_ids.contains(id) {
                DepDepth::Transitive
            } else {
                // Unreachable from workspace members via normal/build deps (e.g. dev-only).
                continue;
            }
        } else {
            DepDepth::Direct
        };

        let source_raw = pkg.get("source").and_then(Value::as_str);
        let source_kind = match parse_cargo_source(source_raw, manifest_str) {
            Ok(kind) => kind,
            Err(_) => continue,
        };

        let org_owned = match &source_kind {
            CargoSourceKind::Git { url, .. } => url_matches_owned_org(url, &opts.owned_orgs),
            CargoSourceKind::LocalPath => path_matches_owned_org(root_dir, &opts.owned_orgs),
            CargoSourceKind::CratesIo | CargoSourceKind::Registry(_) => false,
        };
        let promoted_owned = org_owned
            || (source_kind == CargoSourceKind::LocalPath && opts.mode == DepsMode::Owned);
        let depth = if promoted_owned {
            DepDepth::OwnedFirstParty
        } else {
            base_depth
        };

        if !include_for_mode(opts.mode, depth) {
            continue;
        }

        let cache_key = cargo_cache_key(name, version, &source_kind, root_dir);
        let repo_id = if depth == DepDepth::OwnedFirstParty {
            name.to_owned()
        } else {
            format!("dep:cargo:{name}@{version}")
        };
        out.push(ResolvedDep {
            repo_id,
            package_name: name.to_owned(),
            version: Some(version.to_owned()),
            ecosystem: DepEcosystem::Cargo,
            depth,
            root_dir: root_dir.to_path_buf(),
            cache_key,
            used_by: BTreeSet::from([repo_name.to_owned()]),
        });
    }

    Ok(out)
}

/// Check whether `text` is a valid unit2nix v2 `build-plan.json` document.
pub fn is_valid_unit2nix_v2_plan(text: &str) -> bool {
    let Ok(val) = serde_json::from_str::<Value>(text) else {
        return false;
    };
    val.get("version").and_then(Value::as_u64) == Some(2)
        && val
            .get("workspaceMembers")
            .and_then(Value::as_object)
            .is_some()
        && val.get("crates").and_then(Value::as_object).is_some()
}

/// Pure parser for a checked-in unit2nix v2 `build-plan.json` file.
///
/// Used as a zero-subprocess fallback when `cargo metadata` is unavailable (e.g. strict
/// offline environments with pre-populated `$CARGO_HOME/registry/src`). Skips `testOnly`
/// entries and `stdlib` (`-Z build-std`) sources.
pub fn parse_unit2nix_plan_deps(
    repo_name: &str,
    plan_json: &str,
    repo_dir: &Path,
    first_party_roots: &[PathBuf],
    registry_src_dirs: &[PathBuf],
    opts: &DepResolveOptions,
) -> Result<Vec<ResolvedDep>, String> {
    if opts.mode == DepsMode::None {
        return Ok(Vec::new());
    }
    let val: Value = serde_json::from_str(plan_json)
        .map_err(|e| format!("failed to parse build-plan.json for `{repo_name}`: {e}"))?;
    if val.get("version").and_then(Value::as_u64) != Some(2) {
        return Err(format!(
            "unsupported build-plan.json version for `{repo_name}` (expected 2)"
        ));
    }
    let workspace_members: BTreeSet<String> = val
        .get("workspaceMembers")
        .and_then(Value::as_object)
        .ok_or_else(|| format!("build-plan.json for `{repo_name}` missing `workspaceMembers`"))?
        .values()
        .filter_map(|v| v.as_str().map(str::to_owned))
        .collect();
    let crates = val
        .get("crates")
        .and_then(Value::as_object)
        .ok_or_else(|| format!("build-plan.json for `{repo_name}` missing `crates`"))?;

    let mut adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (pkg_id, krate) in crates {
        if krate.get("testOnly").and_then(Value::as_bool) == Some(true) {
            continue;
        }
        let mut deps = Vec::new();
        for field in ["dependencies", "buildDependencies"] {
            if let Some(arr) = krate.get(field).and_then(Value::as_array) {
                for dep in arr {
                    if let Some(target_id) = dep.get("packageId").and_then(Value::as_str) {
                        deps.push(target_id.to_owned());
                    }
                }
            }
        }
        adj.insert(pkg_id.clone(), deps);
    }

    let mut direct_ids: BTreeSet<String> = BTreeSet::new();
    for member_id in &workspace_members {
        if let Some(deps) = adj.get(member_id) {
            for dep_id in deps {
                if !workspace_members.contains(dep_id) {
                    direct_ids.insert(dep_id.clone());
                }
            }
        }
    }
    let mut transitive_ids: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = direct_ids.iter().cloned().collect();
    while let Some(curr) = queue.pop_front() {
        if let Some(deps) = adj.get(&curr) {
            for dep_id in deps {
                if !workspace_members.contains(dep_id)
                    && !direct_ids.contains(dep_id)
                    && transitive_ids.insert(dep_id.clone())
                {
                    queue.push_back(dep_id.clone());
                }
            }
        }
    }

    let mut out = Vec::new();
    for (pkg_id, krate) in crates {
        if workspace_members.contains(pkg_id)
            || krate.get("testOnly").and_then(Value::as_bool) == Some(true)
        {
            continue;
        }
        let base_depth = if direct_ids.contains(pkg_id) {
            DepDepth::Direct
        } else if transitive_ids.contains(pkg_id) {
            DepDepth::Transitive
        } else {
            continue;
        };
        let Some(name) = krate.get("crateName").and_then(Value::as_str) else {
            continue;
        };
        let Some(version) = krate.get("version").and_then(Value::as_str) else {
            continue;
        };
        let Some(source) = krate.get("source").and_then(Value::as_object) else {
            continue;
        };
        let Some(src_type) = source.get("type").and_then(Value::as_str) else {
            continue;
        };

        let (source_kind, root_dir) = match src_type {
            "stdlib" => continue,
            "local" => {
                let raw_path = source.get("path").and_then(Value::as_str).unwrap_or(".");
                let normalized = if raw_path == "." { "" } else { raw_path };
                let candidate = if Path::new(normalized).is_absolute() {
                    PathBuf::from(normalized)
                } else if normalized.is_empty() {
                    repo_dir.to_path_buf()
                } else {
                    repo_dir.join(normalized)
                };
                if is_under_any_root(&candidate, first_party_roots) {
                    continue;
                }
                (CargoSourceKind::LocalPath, candidate)
            }
            "crates-io" | "registry" => {
                let kind = if src_type == "crates-io" {
                    CargoSourceKind::CratesIo
                } else {
                    let index = source
                        .get("index")
                        .and_then(Value::as_str)
                        .unwrap_or_default()
                        .to_owned();
                    CargoSourceKind::Registry(index)
                };
                let folder = format!("{name}-{version}");
                let Some(found) = registry_src_dirs
                    .iter()
                    .map(|idx_dir| idx_dir.join(&folder))
                    .find(|p| p.join("Cargo.toml").is_file())
                else {
                    continue;
                };
                (kind, found)
            }
            "git" => {
                let url = source
                    .get("url")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_owned();
                let rev = source
                    .get("rev")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_owned();
                let sub_dir = source
                    .get("subDir")
                    .and_then(Value::as_str)
                    .map(str::to_owned);
                // Git checkout dirs require cargo metadata or git checkouts scan; skip if not on disk.
                let _ = (url, rev, sub_dir);
                continue;
            }
            _ => continue,
        };

        let org_owned = match &source_kind {
            CargoSourceKind::Git { url, .. } => url_matches_owned_org(url, &opts.owned_orgs),
            CargoSourceKind::LocalPath => path_matches_owned_org(&root_dir, &opts.owned_orgs),
            CargoSourceKind::CratesIo | CargoSourceKind::Registry(_) => false,
        };
        let promoted_owned = org_owned
            || (source_kind == CargoSourceKind::LocalPath && opts.mode == DepsMode::Owned);
        let depth = if promoted_owned {
            DepDepth::OwnedFirstParty
        } else {
            base_depth
        };
        if !include_for_mode(opts.mode, depth) {
            continue;
        }
        let cache_key = cargo_cache_key(name, version, &source_kind, &root_dir);
        let repo_id = if depth == DepDepth::OwnedFirstParty {
            name.to_owned()
        } else {
            format!("dep:cargo:{name}@{version}")
        };
        out.push(ResolvedDep {
            repo_id,
            package_name: name.to_owned(),
            version: Some(version.to_owned()),
            ecosystem: DepEcosystem::Cargo,
            depth,
            root_dir,
            cache_key,
            used_by: BTreeSet::from([repo_name.to_owned()]),
        });
    }

    Ok(out)
}

/// Resolve a `flake.lock` input reference (either a node name string or a `follows` array
/// relative to `root_name`) into the target node key in `nodes`.
fn resolve_flake_input_ref<'a>(
    nodes: &'a serde_json::Map<String, Value>,
    root_name: &'a str,
    target: &'a Value,
    depth: usize,
) -> Option<&'a str> {
    if depth >= MAX_FLAKE_FOLLOWS_DEPTH {
        return None;
    }
    if let Some(node_key) = target.as_str() {
        return nodes.contains_key(node_key).then_some(node_key);
    }
    let segments = target.as_array()?;
    let mut current = root_name;
    for seg in segments {
        let seg_name = seg.as_str()?;
        let next_val = nodes
            .get(current)?
            .get("inputs")?
            .as_object()?
            .get(seg_name)?;
        current = resolve_flake_input_ref(nodes, root_name, next_val, depth + 1)?;
    }
    Some(current)
}

/// Pure parser for Nix `flake.lock` JSON.
///
/// Discovers direct (`root.inputs`) and transitive (`nodes`) flake inputs, resolves
/// `follows` arrays safely, detects owned-org inputs, and filters according to `opts.mode`.
pub fn parse_flake_lock_inputs(
    lock_json: &str,
    opts: &DepResolveOptions,
) -> Result<Vec<FlakeLockInput>, String> {
    if opts.mode == DepsMode::None {
        return Ok(Vec::new());
    }
    let val: Value = serde_json::from_str(lock_json)
        .map_err(|e| format!("failed to parse flake.lock JSON: {e}"))?;
    let nodes = val
        .get("nodes")
        .and_then(Value::as_object)
        .ok_or_else(|| "flake.lock missing `nodes` object".to_owned())?;
    let root_name = val.get("root").and_then(Value::as_str).unwrap_or("root");
    let Some(root_node) = nodes.get(root_name) else {
        return Ok(Vec::new());
    };

    let mut direct_names: BTreeMap<String, String> = BTreeMap::new();
    if let Some(root_inputs) = root_node.get("inputs").and_then(Value::as_object) {
        for (input_name, target) in root_inputs {
            if let Some(node_key) = resolve_flake_input_ref(nodes, root_name, target, 0)
                && node_key != root_name
            {
                direct_names
                    .entry(node_key.to_owned())
                    .or_insert_with(|| input_name.clone());
            }
        }
    }

    // Walk reachable transitive nodes so we capture input names deterministically.
    let mut transitive_names: BTreeMap<String, String> = BTreeMap::new();
    let mut queue: VecDeque<String> = direct_names.keys().cloned().collect();
    let mut visited: BTreeSet<String> = direct_names.keys().cloned().collect();
    visited.insert(root_name.to_owned());
    while let Some(node_key) = queue.pop_front() {
        let Some(inputs) = nodes
            .get(&node_key)
            .and_then(|n| n.get("inputs"))
            .and_then(Value::as_object)
        else {
            continue;
        };
        for (input_name, target) in inputs {
            if let Some(child_key) = resolve_flake_input_ref(nodes, root_name, target, 0)
                && visited.insert(child_key.to_owned())
            {
                transitive_names.insert(child_key.to_owned(), input_name.clone());
                queue.push_back(child_key.to_owned());
            }
        }
    }

    let mut out = Vec::new();
    for (node_key, node_val) in nodes {
        if node_key == root_name {
            continue;
        }
        let Some(locked) = node_val.get("locked").and_then(Value::as_object) else {
            continue;
        };
        let (input_name, base_depth) = if let Some(name) = direct_names.get(node_key) {
            (name.clone(), DepDepth::Direct)
        } else if let Some(name) = transitive_names.get(node_key) {
            (name.clone(), DepDepth::Transitive)
        } else {
            (node_key.clone(), DepDepth::Transitive)
        };

        let lock_type = locked.get("type").and_then(Value::as_str).unwrap_or("");
        let owner = locked
            .get("owner")
            .and_then(Value::as_str)
            .map(str::to_owned);
        let repo = locked
            .get("repo")
            .and_then(Value::as_str)
            .map(str::to_owned);
        let url = locked.get("url").and_then(Value::as_str).map(str::to_owned);
        let rev = locked.get("rev").and_then(Value::as_str).map(str::to_owned);
        let nar_hash = locked
            .get("narHash")
            .and_then(Value::as_str)
            .map(str::to_owned);

        let package_name = repo
            .clone()
            .or_else(|| {
                url.as_deref()
                    .and_then(extract_url_owner_repo)
                    .map(|(_, r)| r)
            })
            .unwrap_or_else(|| input_name.clone());

        let version = rev
            .as_deref()
            .map(|r| r.chars().take(12).collect::<String>())
            .filter(|s| !s.is_empty());

        let org_owned = owner
            .as_deref()
            .is_some_and(|o| matches_owned_org(o, &opts.owned_orgs))
            || url
                .as_deref()
                .is_some_and(|u| url_matches_owned_org(u, &opts.owned_orgs));
        let promoted_owned = org_owned || (lock_type == "path" && opts.mode == DepsMode::Owned);
        let depth = if promoted_owned {
            DepDepth::OwnedFirstParty
        } else {
            base_depth
        };

        if !include_for_mode(opts.mode, depth) {
            continue;
        }

        let identity = nar_hash
            .as_deref()
            .or(rev.as_deref())
            .or(url.as_deref())
            .unwrap_or(node_key.as_str());
        let id_hash = short_hash(&[
            (b"eco", b"nix"),
            (b"pkg", package_name.as_bytes()),
            (b"id", identity.as_bytes()),
        ]);
        let cache_key = format!("nix:{package_name}:{id_hash}");

        out.push(FlakeLockInput {
            input_name,
            node_key: node_key.clone(),
            package_name,
            version,
            nar_hash,
            owner,
            url,
            depth,
            cache_key,
        });
    }

    Ok(out)
}

/// Pure mapper combining `flake.lock` JSON with `nix flake archive --json --dry-run` JSON
/// to yield `node_key -> /nix/store/...` paths without ambiguity across aliased inputs.
pub fn map_flake_archive_paths(
    lock_json: &str,
    archive_json: &str,
) -> Result<BTreeMap<String, PathBuf>, String> {
    let lock_val: Value = serde_json::from_str(lock_json)
        .map_err(|e| format!("failed to parse flake.lock JSON: {e}"))?;
    let archive_val: Value = serde_json::from_str(archive_json)
        .map_err(|e| format!("failed to parse nix flake archive JSON: {e}"))?;
    let nodes = lock_val
        .get("nodes")
        .and_then(Value::as_object)
        .ok_or_else(|| "flake.lock missing `nodes` object".to_owned())?;
    let root_name = lock_val
        .get("root")
        .and_then(Value::as_str)
        .unwrap_or("root");

    let mut out = BTreeMap::new();
    let mut visited = BTreeSet::new();
    walk_archive_tree(
        nodes,
        root_name,
        root_name,
        &archive_val,
        &mut visited,
        &mut out,
    );
    Ok(out)
}

fn walk_archive_tree(
    nodes: &serde_json::Map<String, Value>,
    root_name: &str,
    node_key: &str,
    archive_node: &Value,
    visited: &mut BTreeSet<String>,
    out: &mut BTreeMap<String, PathBuf>,
) {
    let Some(archive_inputs) = archive_node.get("inputs").and_then(Value::as_object) else {
        return;
    };
    let lock_inputs = nodes
        .get(node_key)
        .and_then(|n| n.get("inputs"))
        .and_then(Value::as_object);
    for (input_name, child_archive) in archive_inputs {
        let Some(child_key) = lock_inputs
            .and_then(|m| m.get(input_name))
            .and_then(|target| resolve_flake_input_ref(nodes, root_name, target, 0))
        else {
            continue;
        };
        if let Some(store_path) = child_archive.get("path").and_then(Value::as_str) {
            out.entry(child_key.to_owned())
                .or_insert_with(|| PathBuf::from(store_path));
        }
        if visited.insert(child_key.to_owned()) {
            walk_archive_tree(nodes, root_name, child_key, child_archive, visited, out);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum DedupKey {
    Cargo {
        package_name: String,
        version: Option<String>,
        root_dir: PathBuf,
    },
    Nix {
        /// Canonical store path (or NAR-keyed identity via `cache_key` / `root_dir`).
        identity: String,
    },
    Lake {
        package_name: String,
        version: Option<String>,
        root_dir: PathBuf,
    },
}

fn dedup_key_for(dep: &ResolvedDep) -> DedupKey {
    match dep.ecosystem {
        DepEcosystem::Cargo => DedupKey::Cargo {
            package_name: dep.package_name.clone(),
            version: dep.version.clone(),
            root_dir: dep.root_dir.clone(),
        },
        DepEcosystem::Nix => DedupKey::Nix {
            identity: dep.root_dir.to_string_lossy().into_owned(),
        },
        DepEcosystem::Lake => DedupKey::Lake {
            package_name: dep.package_name.clone(),
            version: dep.version.clone(),
            root_dir: dep.root_dir.clone(),
        },
    }
}

fn base_repo_id(dep: &ResolvedDep) -> String {
    if dep.depth == DepDepth::OwnedFirstParty {
        return dep.package_name.clone();
    }
    match dep.ecosystem {
        DepEcosystem::Cargo => match &dep.version {
            Some(ver) if !ver.is_empty() => format!("dep:cargo:{}@{ver}", dep.package_name),
            _ => format!("dep:cargo:{}", dep.package_name),
        },
        DepEcosystem::Nix => match &dep.version {
            Some(ver) if !ver.is_empty() => format!("dep:nix:{}@{ver}", dep.package_name),
            _ => format!("dep:nix:{}", dep.package_name),
        },
        DepEcosystem::Lake => match &dep.version {
            Some(ver) if !ver.is_empty() => format!("dep:lake:{}@{ver}", dep.package_name),
            _ => format!("dep:lake:{}", dep.package_name),
        },
    }
}

/// Globally deduplicate resolved dependencies across all repositories:
/// - merges `used_by` sets,
/// - upgrades depth (`OwnedFirstParty > Direct > Transitive`),
/// - assigns canonical unique `repo_id`s (disambiguating any collision with first-party
///   repo names or another dependency), and
/// - sorts deterministically by `(repo_id, cache_key)`.
pub fn merge_resolved_deps(
    deps: Vec<ResolvedDep>,
    first_party_names: &BTreeSet<String>,
) -> Vec<ResolvedDep> {
    let mut merged: BTreeMap<DedupKey, ResolvedDep> = BTreeMap::new();
    for dep in deps {
        let key = dedup_key_for(&dep);
        match merged.get_mut(&key) {
            Some(existing) => {
                existing.used_by.extend(dep.used_by);
                existing.depth = existing.depth.max(dep.depth);
                if dep.ecosystem == DepEcosystem::Nix && dep.package_name < existing.package_name {
                    existing.package_name = dep.package_name;
                    existing.cache_key = dep.cache_key;
                }
            }
            None => {
                merged.insert(key, dep);
            }
        }
    }

    let mut list: Vec<ResolvedDep> = merged.into_values().collect();
    // Compute base repo_ids and detect collisions against both first-party repos and peers.
    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    for dep in &mut list {
        dep.repo_id = base_repo_id(dep);
        *id_counts.entry(dep.repo_id.clone()).or_default() += 1;
    }
    for dep in &mut list {
        let collides_peer = id_counts.get(&dep.repo_id).copied().unwrap_or(0) > 1;
        let collides_first_party = first_party_names.contains(&dep.repo_id);
        if collides_peer || collides_first_party {
            let suffix = &short_hash(&[
                (b"repo-id", dep.repo_id.as_bytes()),
                (b"cache-key", dep.cache_key.as_bytes()),
            ])[..8];
            dep.repo_id = format!("{}:{suffix}", dep.repo_id);
        }
    }

    list.sort_by(|a, b| {
        a.repo_id
            .cmp(&b.repo_id)
            .then_with(|| a.cache_key.cmp(&b.cache_key))
            .then_with(|| a.root_dir.cmp(&b.root_dir))
    });
    list
}

/// Inspect an out-of-tree local path dependency's `origin` remote URL strictly offline
/// (matching `unit2nix/src/source.rs` git safety flags) to see if it belongs to `owned_orgs`.
fn local_git_origin_url(dir: &Path) -> Option<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["--no-optional-locks", "--no-replace-objects"])
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_ALLOW_PROTOCOL", "")
        .args(["remote", "get-url", "origin"])
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let url = String::from_utf8(output.stdout).ok()?;
    let trimmed = url.trim();
    (!trimmed.is_empty()).then(|| normalize_git_url(trimmed))
}

fn canonical_home_dir() -> Option<PathBuf> {
    std::env::var_os("HOME")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
        .and_then(|p| fs::canonicalize(p).ok())
}

/// Validate a Cargo dependency root directory:
/// - must exist and be a non-symlink regular directory,
/// - `<root>/Cargo.toml` must exist and be a non-symlink regular file,
/// - canonical path must not be `/` or `$HOME`.
fn validate_cargo_dep_root(dep_root: &Path, home_dir: Option<&Path>) -> Result<PathBuf, String> {
    let dir_meta = fs::symlink_metadata(dep_root)
        .map_err(|e| format!("dep root {} is not accessible: {e}", dep_root.display()))?;
    if dir_meta.file_type().is_symlink() {
        return Err(format!(
            "refusing symlinked Cargo dependency root {}",
            dep_root.display()
        ));
    }
    if !dir_meta.file_type().is_dir() {
        return Err(format!(
            "Cargo dependency root {} is not a directory",
            dep_root.display()
        ));
    }
    let manifest = dep_root.join("Cargo.toml");
    let manifest_meta = fs::symlink_metadata(&manifest)
        .map_err(|e| format!("dep manifest {} is not accessible: {e}", manifest.display()))?;
    if manifest_meta.file_type().is_symlink() || !manifest_meta.file_type().is_file() {
        return Err(format!(
            "refusing non-regular or symlinked Cargo manifest {}",
            manifest.display()
        ));
    }
    let canonical = fs::canonicalize(dep_root)
        .map_err(|e| format!("failed to canonicalize {}: {e}", dep_root.display()))?;
    if canonical.parent().is_none() {
        return Err(format!(
            "refusing filesystem root as Cargo dependency directory {}",
            canonical.display()
        ));
    }
    if home_dir.is_some_and(|home| canonical == home) {
        return Err(format!(
            "refusing $HOME as Cargo dependency directory {}",
            canonical.display()
        ));
    }
    Ok(canonical)
}

/// Validate a Nix dependency root directory:
/// - must exist and be a non-symlink regular directory,
/// - canonical path MUST reside under `/nix/store/`.
fn validate_nix_dep_root(store_path: &Path) -> Result<PathBuf, String> {
    let meta = fs::symlink_metadata(store_path).map_err(|e| {
        format!(
            "Nix store path {} is not accessible: {e}",
            store_path.display()
        )
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(format!(
            "refusing non-directory or symlinked Nix path {}",
            store_path.display()
        ));
    }
    let canonical = fs::canonicalize(store_path)
        .map_err(|e| format!("failed to canonicalize {}: {e}", store_path.display()))?;
    let nix_store = Path::new("/nix/store");
    if !canonical.starts_with(nix_store) || canonical == nix_store {
        return Err(format!(
            "refusing Nix dependency path outside /nix/store: {}",
            canonical.display()
        ));
    }
    Ok(canonical)
}

fn discover_cargo_registry_src_dirs() -> Vec<PathBuf> {
    let cargo_home = std::env::var_os("CARGO_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME")
                .map(PathBuf::from)
                .filter(|p| p.is_absolute())
                .map(|h| h.join(".cargo"))
        });
    let Some(src_root) = cargo_home.map(|h| h.join("registry").join("src")) else {
        return Vec::new();
    };
    let Ok(entries) = fs::read_dir(&src_root) else {
        return Vec::new();
    };
    let mut dirs: Vec<PathBuf> = entries
        .filter_map(|e| e.ok())
        .filter(|e| e.file_type().is_ok_and(|t| t.is_dir()))
        .map(|e| e.path())
        .collect();
    dirs.sort();
    dirs
}

fn read_checked_in_unit2nix_plan(repo_dir: &Path) -> Option<String> {
    let plan_path = repo_dir.join("build-plan.json");
    let meta = fs::symlink_metadata(&plan_path).ok()?;
    if meta.file_type().is_symlink()
        || !meta.file_type().is_file()
        || meta.len() > MAX_BUILD_PLAN_BYTES
    {
        return None;
    }
    let text = fs::read_to_string(&plan_path).ok()?;
    is_valid_unit2nix_v2_plan(&text).then_some(text)
}

fn run_cargo_metadata(
    repo_dir: &Path,
    offline: bool,
    require_locked: bool,
) -> Result<String, String> {
    let manifest_path = repo_dir.join("Cargo.toml");
    let mut cmd = Command::new(cargo_program());
    cmd.args(["metadata", "--format-version", "1", "--manifest-path"])
        .arg(&manifest_path)
        .current_dir(repo_dir);
    if require_locked || repo_dir.join("Cargo.lock").is_file() {
        cmd.arg("--locked");
    }
    if offline {
        cmd.arg("--offline");
    }
    let output = cmd
        .output()
        .map_err(|e| format!("failed to execute cargo metadata: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("cargo metadata failed: {}", stderr.trim()));
    }
    String::from_utf8(output.stdout)
        .map_err(|e| format!("cargo metadata output was not valid UTF-8: {e}"))
}

fn run_nix_flake_archive_dry_run(repo_dir: &Path, offline: bool) -> Result<String, String> {
    let mut cmd = Command::new("nix");
    cmd.args([
        "flake",
        "archive",
        "--json",
        "--dry-run",
        "--no-write-lock-file",
    ]);
    if offline {
        cmd.arg("--offline");
    }
    cmd.current_dir(repo_dir);
    let output = cmd
        .output()
        .map_err(|e| format!("failed to execute nix flake archive: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("nix flake archive failed: {}", stderr.trim()));
    }
    String::from_utf8(output.stdout)
        .map_err(|e| format!("nix flake archive output was not valid UTF-8: {e}"))
}

/// Resolve Cargo and Nix flake dependencies across all input first-party repositories.
///
/// - Never mutates `Cargo.lock` (`--locked` when present) or `flake.lock` (`--no-write-lock-file`).
/// - Canonicalizes all first-party roots so already-scanned repos are never re-scanned as deps.
/// - Records non-fatal skips (missing offline cache, unavailable `nix`, unrealized store paths,
///   symlinked dep roots) in [`ResolvedDepSet::warnings`] instead of aborting the fleet scan.
pub fn resolve_dependencies(
    repos: &[(String, PathBuf)],
    opts: &DepResolveOptions,
) -> Result<ResolvedDepSet, String> {
    if opts.mode == DepsMode::None {
        return Ok(ResolvedDepSet::default());
    }

    let mut canonical_repos: Vec<(String, PathBuf)> = Vec::with_capacity(repos.len());
    for (name, dir) in repos {
        let canonical = fs::canonicalize(dir).map_err(|e| {
            format!(
                "repository `{name}` path {} is not accessible: {e}",
                dir.display()
            )
        })?;
        if !canonical.is_dir() {
            return Err(format!(
                "repository `{name}` path {} is not a directory",
                canonical.display()
            ));
        }
        canonical_repos.push((name.clone(), canonical));
    }
    canonical_repos.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    let first_party_roots: Vec<PathBuf> = canonical_repos.iter().map(|(_, p)| p.clone()).collect();
    let first_party_names: BTreeSet<String> =
        canonical_repos.iter().map(|(n, _)| n.clone()).collect();
    let home_dir = canonical_home_dir();

    let mut result = ResolvedDepSet::default();
    let mut collected: Vec<ResolvedDep> = Vec::new();

    let resolve_rust = opts.languages.contains(&SourceLanguage::Rust);
    let resolve_nix = opts.languages.contains(&SourceLanguage::Nix)
        || opts.languages.contains(&SourceLanguage::Nickel);

    for (repo_name, repo_dir) in &canonical_repos {
        if resolve_rust {
            let plan_text = read_checked_in_unit2nix_plan(repo_dir);
            if let Some(plan) = &plan_text {
                result
                    .unit2nix_plans
                    .push((repo_name.clone(), plan.clone()));
            }
            if repo_dir.join("Cargo.toml").is_file() {
                match run_cargo_metadata(repo_dir, opts.offline, opts.require_locked) {
                    Ok(metadata_json) => {
                        // In Direct mode with owned_orgs, parse Transitive candidates first so
                        // out-of-tree local path deps whose git `origin` matches `owned_orgs`
                        // can be promoted to `OwnedFirstParty` before final mode filtering.
                        let parse_opts =
                            if opts.mode == DepsMode::Direct && !opts.owned_orgs.is_empty() {
                                DepResolveOptions {
                                    mode: DepsMode::Transitive,
                                    ..opts.clone()
                                }
                            } else {
                                opts.clone()
                            };
                        match parse_cargo_metadata_deps(
                            repo_name,
                            &metadata_json,
                            &first_party_roots,
                            &parse_opts,
                        ) {
                            Ok(candidates) => {
                                filter_and_push_cargo_deps(
                                    repo_name,
                                    candidates,
                                    &first_party_roots,
                                    home_dir.as_deref(),
                                    opts,
                                    &mut collected,
                                    &mut result.warnings,
                                );
                            }
                            Err(e) => result
                                .warnings
                                .push(format!("{repo_name}: skipped Cargo deps: {e}")),
                        }
                        result
                            .cargo_metadata_json
                            .push((repo_name.clone(), metadata_json));
                    }
                    Err(err) => {
                        result
                            .warnings
                            .push(format!("{repo_name}: Cargo metadata skipped: {err}"));
                        if let Some(plan) = &plan_text {
                            let registry_dirs = discover_cargo_registry_src_dirs();
                            if let Ok(candidates) = parse_unit2nix_plan_deps(
                                repo_name,
                                plan,
                                repo_dir,
                                &first_party_roots,
                                &registry_dirs,
                                opts,
                            ) {
                                filter_and_push_cargo_deps(
                                    repo_name,
                                    candidates,
                                    &first_party_roots,
                                    home_dir.as_deref(),
                                    opts,
                                    &mut collected,
                                    &mut result.warnings,
                                );
                            }
                        }
                    }
                }
            }
        }

        if resolve_nix {
            let lock_path = repo_dir.join("flake.lock");
            if let Ok(meta) = fs::symlink_metadata(&lock_path)
                && !meta.file_type().is_symlink()
                && meta.file_type().is_file()
            {
                resolve_nix_flake_for_repo(
                    repo_name,
                    repo_dir,
                    &lock_path,
                    opts,
                    &mut collected,
                    &mut result.warnings,
                );
            }
        }

        if opts.languages.contains(&SourceLanguage::Lean) {
            let lake_manifest = repo_dir.join("lake-manifest.json");
            if fs::symlink_metadata(&lake_manifest)
                .is_ok_and(|m| m.file_type().is_file() && !m.file_type().is_symlink())
            {
                let ctx = LakeResolveCtx {
                    repo_name,
                    repo_dir,
                    manifest_path: &lake_manifest,
                    first_party_roots: &first_party_roots,
                    home_dir: home_dir.as_deref(),
                    opts,
                };
                resolve_lake_manifest_for_repo(&ctx, &mut collected, &mut result.warnings);
            }
        }
    }

    result.deps = merge_resolved_deps(collected, &first_party_names);
    Ok(result)
}

fn filter_and_push_cargo_deps(
    repo_name: &str,
    candidates: Vec<ResolvedDep>,
    first_party_roots: &[PathBuf],
    home_dir: Option<&Path>,
    opts: &DepResolveOptions,
    collected: &mut Vec<ResolvedDep>,
    warnings: &mut Vec<String>,
) {
    for mut dep in candidates {
        let canonical = match validate_cargo_dep_root(&dep.root_dir, home_dir) {
            Ok(path) => path,
            Err(reason) => {
                warnings.push(format!(
                    "{repo_name}: skipped Cargo dep `{}`: {reason}",
                    dep.package_name
                ));
                continue;
            }
        };
        if is_under_any_root(&canonical, first_party_roots) {
            continue;
        }
        if dep.depth != DepDepth::OwnedFirstParty
            && !opts.owned_orgs.is_empty()
            && dep.cache_key.contains(":path-")
            && local_git_origin_url(&canonical)
                .is_some_and(|url| url_matches_owned_org(&url, &opts.owned_orgs))
        {
            dep.depth = DepDepth::OwnedFirstParty;
        }
        dep.root_dir = canonical;
        if include_for_mode(opts.mode, dep.depth) {
            collected.push(dep);
        }
    }
}

fn is_safe_rel_subpath(rel: &str) -> bool {
    !rel.is_empty()
        && Path::new(rel)
            .components()
            .all(|c| matches!(c, Component::Normal(_) | Component::CurDir))
}

fn validate_lake_dep_root(dep_root: &Path, home_dir: Option<&Path>) -> Result<PathBuf, String> {
    let dir_meta = fs::symlink_metadata(dep_root)
        .map_err(|e| format!("Lake dep root {} is not accessible: {e}", dep_root.display()))?;
    if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
        return Err(format!(
            "refusing non-directory or symlinked Lake dependency root {}",
            dep_root.display()
        ));
    }
    let canonical = fs::canonicalize(dep_root)
        .map_err(|e| format!("failed to canonicalize {}: {e}", dep_root.display()))?;
    if canonical.parent().is_none() {
        return Err(format!(
            "refusing filesystem root as Lake dependency directory {}",
            canonical.display()
        ));
    }
    if home_dir.is_some_and(|home| canonical == home) {
        return Err(format!(
            "refusing $HOME as Lake dependency directory {}",
            canonical.display()
        ));
    }
    Ok(canonical)
}

/// Pure parser for Lean 4 `lake-manifest.json` dependency entries.
pub fn parse_lake_manifest_deps(
    manifest_json: &str,
    repo_name: &str,
    repo_dir: &Path,
    opts: &DepResolveOptions,
) -> Result<Vec<ResolvedDep>, String> {
    let doc: Value = serde_json::from_str(manifest_json)
        .map_err(|e| format!("invalid lake-manifest.json: {e}"))?;
    let packages_dir = doc
        .get("packagesDir")
        .and_then(Value::as_str)
        .unwrap_or(".lake/packages");
    if !is_safe_rel_subpath(packages_dir) {
        return Err(format!(
            "unsafe packagesDir `{packages_dir}` in lake-manifest.json"
        ));
    }
    let Some(packages) = doc.get("packages").and_then(Value::as_array) else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    for pkg in packages {
        let Some(name) = pkg.get("name").and_then(Value::as_str) else {
            continue;
        };
        if !is_safe_rel_subpath(name) {
            continue;
        }
        let pkg_type = pkg.get("type").and_then(Value::as_str).unwrap_or("git");
        let inherited = pkg
            .get("inherited")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let url = pkg.get("url").and_then(Value::as_str);
        let scope = pkg
            .get("scope")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty());
        let rev = pkg
            .get("rev")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty());
        let input_rev = pkg
            .get("inputRev")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty());
        let sub_dir = pkg
            .get("subDir")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty());

        let is_owned = !opts.owned_orgs.is_empty()
            && (url.is_some_and(|u| url_matches_owned_org(u, &opts.owned_orgs))
                || scope.is_some_and(|sc| {
                    opts.owned_orgs
                        .iter()
                        .any(|org| org.eq_ignore_ascii_case(sc))
                }));
        let depth = if is_owned {
            DepDepth::OwnedFirstParty
        } else if inherited {
            DepDepth::Transitive
        } else {
            DepDepth::Direct
        };
        if !include_for_mode(opts.mode, depth) {
            continue;
        }

        let mut root_dir = if pkg_type == "path" {
            let Some(dir) = pkg.get("dir").and_then(Value::as_str) else {
                continue;
            };
            repo_dir.join(dir)
        } else {
            repo_dir.join(packages_dir).join(name)
        };
        if let Some(sub) = sub_dir {
            if !is_safe_rel_subpath(sub) {
                continue;
            }
            root_dir = root_dir.join(sub);
        }

        let version = rev
            .map(|r| r.chars().take(12).collect::<String>())
            .or_else(|| input_rev.map(str::to_owned));
        let cache_key = format!(
            "lake:{name}@{}:{}",
            version.as_deref().unwrap_or("local"),
            short_hash(&[
                (b"lake-pkg", name.as_bytes()),
                (b"rev", rev.unwrap_or("").as_bytes()),
                (b"dir", root_dir.to_string_lossy().as_bytes()),
            ])
        );
        out.push(ResolvedDep {
            repo_id: String::new(),
            package_name: name.to_owned(),
            version,
            ecosystem: DepEcosystem::Lake,
            depth,
            root_dir,
            cache_key,
            used_by: BTreeSet::from([repo_name.to_owned()]),
        });
    }
    Ok(out)
}

struct LakeResolveCtx<'a> {
    repo_name: &'a str,
    repo_dir: &'a Path,
    manifest_path: &'a Path,
    first_party_roots: &'a [PathBuf],
    home_dir: Option<&'a Path>,
    opts: &'a DepResolveOptions,
}

fn resolve_lake_manifest_for_repo(
    ctx: &LakeResolveCtx<'_>,
    collected: &mut Vec<ResolvedDep>,
    warnings: &mut Vec<String>,
) {
    let text = match fs::read_to_string(ctx.manifest_path) {
        Ok(text) => text,
        Err(e) => {
            warnings.push(format!(
                "{}: failed to read lake-manifest.json: {e}",
                ctx.repo_name
            ));
            return;
        }
    };
    let candidates = match parse_lake_manifest_deps(&text, ctx.repo_name, ctx.repo_dir, ctx.opts) {
        Ok(deps) => deps,
        Err(e) => {
            warnings.push(format!("{}: {e}", ctx.repo_name));
            return;
        }
    };
    for mut dep in candidates {
        let canonical = match validate_lake_dep_root(&dep.root_dir, ctx.home_dir) {
            Ok(path) => path,
            Err(reason) => {
                warnings.push(format!(
                    "{}: skipped Lake dep `{}`: {reason}",
                    ctx.repo_name, dep.package_name
                ));
                continue;
            }
        };
        let in_lake_pkg_cache = canonical
            .components()
            .any(|c| matches!(c.as_os_str().to_str(), Some(".lake" | "lake-packages")));
        if !in_lake_pkg_cache && is_under_any_root(&canonical, ctx.first_party_roots) {
            continue;
        }
        dep.root_dir = canonical;
        collected.push(dep);
    }
}

fn resolve_nix_flake_for_repo(
    repo_name: &str,
    repo_dir: &Path,
    lock_path: &Path,
    opts: &DepResolveOptions,
    collected: &mut Vec<ResolvedDep>,
    warnings: &mut Vec<String>,
) {
    let lock_json = match fs::read_to_string(lock_path) {
        Ok(text) => text,
        Err(e) => {
            warnings.push(format!("{repo_name}: failed to read flake.lock: {e}"));
            return;
        }
    };
    let inputs = match parse_flake_lock_inputs(&lock_json, opts) {
        Ok(inputs) => inputs,
        Err(e) => {
            warnings.push(format!("{repo_name}: skipped flake.lock: {e}"));
            return;
        }
    };
    if inputs.is_empty() {
        return;
    }
    let archive_json = match run_nix_flake_archive_dry_run(repo_dir, opts.offline) {
        Ok(json) => json,
        Err(e) => {
            warnings.push(format!(
                "{repo_name}: Nix flake store paths unavailable: {e}"
            ));
            return;
        }
    };
    let store_paths = match map_flake_archive_paths(&lock_json, &archive_json) {
        Ok(map) => map,
        Err(e) => {
            warnings.push(format!(
                "{repo_name}: failed to map Nix flake store paths: {e}"
            ));
            return;
        }
    };
    for input in inputs {
        let Some(raw_path) = store_paths.get(&input.node_key) else {
            warnings.push(format!(
                "{repo_name}: Nix flake input `{}` has no resolved store path",
                input.input_name
            ));
            continue;
        };
        let canonical = match validate_nix_dep_root(raw_path) {
            Ok(path) => path,
            Err(reason) => {
                warnings.push(format!(
                    "{repo_name}: skipped Nix input `{}`: {reason}",
                    input.input_name
                ));
                continue;
            }
        };
        let repo_id = if input.depth == DepDepth::OwnedFirstParty {
            input.package_name.clone()
        } else if let Some(ver) = &input.version {
            format!("dep:nix:{}@{ver}", input.package_name)
        } else {
            format!("dep:nix:{}", input.package_name)
        };
        collected.push(ResolvedDep {
            repo_id,
            package_name: input.package_name,
            version: input.version,
            ecosystem: DepEcosystem::Nix,
            depth: input.depth,
            root_dir: canonical,
            cache_key: input.cache_key,
            used_by: BTreeSet::from([repo_name.to_owned()]),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir()
                .join(format!("vein-deps-{label}-{}-{nonce}", std::process::id()));
            fs::create_dir_all(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn rust_opts(mode: DepsMode) -> DepResolveOptions {
        DepResolveOptions {
            mode,
            offline: true,
            require_locked: false,
            owned_orgs: Vec::new(),
            languages: BTreeSet::from([SourceLanguage::Rust]),
        }
    }

    const SAMPLE_CARGO_METADATA: &str = r#"{
      "workspace_members": [
        "path+file:///ws/app/crates/app-bin#0.1.0",
        "path+file:///ws/app/crates/app-core#0.1.0"
      ],
      "packages": [
        {
          "id": "path+file:///ws/app/crates/app-bin#0.1.0",
          "name": "app-bin",
          "version": "0.1.0",
          "source": null,
          "manifest_path": "/ws/app/crates/app-bin/Cargo.toml"
        },
        {
          "id": "path+file:///ws/app/crates/app-core#0.1.0",
          "name": "app-core",
          "version": "0.1.0",
          "source": null,
          "manifest_path": "/ws/app/crates/app-core/Cargo.toml"
        },
        {
          "id": "path+file:///ws/other-first-party#0.1.0",
          "name": "other-first-party",
          "version": "0.1.0",
          "source": null,
          "manifest_path": "/ws/other-first-party/Cargo.toml"
        },
        {
          "id": "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.210",
          "name": "serde",
          "version": "1.0.210",
          "source": "registry+https://github.com/rust-lang/crates.io-index",
          "manifest_path": "/cargo/registry/src/idx/serde-1.0.210/Cargo.toml"
        },
        {
          "id": "sparse+https://index.crates.io/#itoa@1.0.11",
          "name": "itoa",
          "version": "1.0.11",
          "source": "sparse+https://index.crates.io/",
          "manifest_path": "/cargo/registry/src/idx/itoa-1.0.11/Cargo.toml"
        },
        {
          "id": "git+https://github.com/OnixResearch/shared-kit.git?rev=deadbeef#shared-kit@0.2.0",
          "name": "shared-kit",
          "version": "0.2.0",
          "source": "git+https://github.com/OnixResearch/shared-kit.git?rev=deadbeef#deadbeef1234",
          "manifest_path": "/cargo/git/checkouts/shared-kit/deadbeef/crates/kit/Cargo.toml"
        },
        {
          "id": "path+file:///external/local-lib#0.3.0",
          "name": "local-lib",
          "version": "0.3.0",
          "source": null,
          "manifest_path": "/external/local-lib/Cargo.toml"
        },
        {
          "id": "registry+https://github.com/rust-lang/crates.io-index#proptest@1.5.0",
          "name": "proptest",
          "version": "1.5.0",
          "source": "registry+https://github.com/rust-lang/crates.io-index",
          "manifest_path": "/cargo/registry/src/idx/proptest-1.5.0/Cargo.toml"
        }
      ],
      "resolve": {
        "nodes": [
          {
            "id": "path+file:///ws/app/crates/app-bin#0.1.0",
            "dependencies": [
              "path+file:///ws/app/crates/app-core#0.1.0",
              "path+file:///ws/other-first-party#0.1.0",
              "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.210",
              "path+file:///external/local-lib#0.3.0",
              "registry+https://github.com/rust-lang/crates.io-index#proptest@1.5.0"
            ],
            "deps": [
              { "pkg": "path+file:///ws/app/crates/app-core#0.1.0", "dep_kinds": [{"kind": null}] },
              { "pkg": "path+file:///ws/other-first-party#0.1.0", "dep_kinds": [{"kind": null}] },
              { "pkg": "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.210", "dep_kinds": [{"kind": null}] },
              { "pkg": "path+file:///external/local-lib#0.3.0", "dep_kinds": [{"kind": null}] },
              { "pkg": "registry+https://github.com/rust-lang/crates.io-index#proptest@1.5.0", "dep_kinds": [{"kind": "dev"}] }
            ]
          },
          {
            "id": "path+file:///ws/app/crates/app-core#0.1.0",
            "dependencies": [],
            "deps": []
          },
          {
            "id": "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.210",
            "dependencies": [
              "sparse+https://index.crates.io/#itoa@1.0.11",
              "git+https://github.com/OnixResearch/shared-kit.git?rev=deadbeef#shared-kit@0.2.0"
            ],
            "deps": [
              { "pkg": "sparse+https://index.crates.io/#itoa@1.0.11", "dep_kinds": [{"kind": null}] },
              { "pkg": "git+https://github.com/OnixResearch/shared-kit.git?rev=deadbeef#shared-kit@0.2.0", "dep_kinds": [{"kind": null}] }
            ]
          }
        ]
      }
    }"#;

    #[test]
    fn parse_deps_mode_accepts_all_variants_and_rejects_unknown() {
        assert_eq!(parse_deps_mode("none").unwrap(), DepsMode::None);
        assert_eq!(parse_deps_mode("Direct").unwrap(), DepsMode::Direct);
        assert_eq!(
            parse_deps_mode(" TRANSITIVE ").unwrap(),
            DepsMode::Transitive
        );
        assert_eq!(parse_deps_mode("owned").unwrap(), DepsMode::Owned);
        let err = parse_deps_mode("all").unwrap_err();
        assert!(err.contains("unknown dependency mode"), "{err}");
    }

    #[test]
    fn parse_cargo_source_matches_crates_io_exactly_and_extracts_git_subdir() {
        assert_eq!(
            parse_cargo_source(
                Some("registry+https://github.com/rust-lang/crates.io-index"),
                ""
            )
            .unwrap(),
            CargoSourceKind::CratesIo
        );
        assert_eq!(
            parse_cargo_source(Some("sparse+https://index.crates.io/"), "").unwrap(),
            CargoSourceKind::CratesIo
        );
        assert_eq!(
            parse_cargo_source(Some("sparse+https://index.crates.io/alt/"), "").unwrap(),
            CargoSourceKind::Registry("https://index.crates.io/alt/".to_owned())
        );
        assert_eq!(
            parse_cargo_source(
                Some("git+https://github.com/OnixResearch/mono.git?branch=main#abc123"),
                "/home/u/.cargo/git/checkouts/mono/abc123/crates/sub/Cargo.toml"
            )
            .unwrap(),
            CargoSourceKind::Git {
                url: "https://github.com/OnixResearch/mono.git".to_owned(),
                rev: "abc123".to_owned(),
                sub_dir: Some("crates/sub".to_owned()),
            }
        );
        assert_eq!(
            parse_cargo_source(None, "/x/Cargo.toml").unwrap(),
            CargoSourceKind::LocalPath
        );
        assert!(parse_cargo_source(Some("git+https://github.com/a/b"), "").is_err());
        assert!(parse_cargo_source(Some("future+https://example.com"), "").is_err());
        assert_eq!(
            normalize_git_url("git@github.com:OnixResearch/vein.git"),
            "https://github.com/OnixResearch/vein.git"
        );
        assert_eq!(
            normalize_git_url("ssh://git@github.com/OnixResearch/vein.git"),
            "https://github.com/OnixResearch/vein.git"
        );
        assert_eq!(compute_git_subdir("/random/path/Cargo.toml"), None);
    }

    #[test]
    fn parse_cargo_metadata_filters_direct_transitive_owned_and_excludes_first_party() {
        let roots = vec![
            PathBuf::from("/ws/app"),
            PathBuf::from("/ws/other-first-party"),
        ];

        // None mode yields empty.
        assert!(
            parse_cargo_metadata_deps(
                "app",
                SAMPLE_CARGO_METADATA,
                &roots,
                &rust_opts(DepsMode::None)
            )
            .unwrap()
            .is_empty()
        );

        // Direct mode: only direct non-dev deps outside first-party roots (serde + local-lib).
        let direct = parse_cargo_metadata_deps(
            "app",
            SAMPLE_CARGO_METADATA,
            &roots,
            &rust_opts(DepsMode::Direct),
        )
        .unwrap();
        let names: Vec<(&str, DepDepth)> = direct
            .iter()
            .map(|d| (d.package_name.as_str(), d.depth))
            .collect();
        assert_eq!(
            names,
            vec![("serde", DepDepth::Direct), ("local-lib", DepDepth::Direct),]
        );

        // Direct mode + owned_orgs = ["onixresearch"] promotes transitive owned git dep!
        let mut owned_direct_opts = rust_opts(DepsMode::Direct);
        owned_direct_opts.owned_orgs = vec!["onixresearch".to_owned()];
        let direct_with_owned =
            parse_cargo_metadata_deps("app", SAMPLE_CARGO_METADATA, &roots, &owned_direct_opts)
                .unwrap();
        let names: Vec<(&str, DepDepth, &str)> = direct_with_owned
            .iter()
            .map(|d| (d.package_name.as_str(), d.depth, d.repo_id.as_str()))
            .collect();
        assert_eq!(
            names,
            vec![
                ("serde", DepDepth::Direct, "dep:cargo:serde@1.0.210"),
                ("shared-kit", DepDepth::OwnedFirstParty, "shared-kit"),
                ("local-lib", DepDepth::Direct, "dep:cargo:local-lib@0.3.0"),
            ]
        );

        // Transitive mode includes itoa + shared-kit (never proptest dev-dep or other-first-party).
        let transitive = parse_cargo_metadata_deps(
            "app",
            SAMPLE_CARGO_METADATA,
            &roots,
            &rust_opts(DepsMode::Transitive),
        )
        .unwrap();
        let trans_names: BTreeSet<&str> =
            transitive.iter().map(|d| d.package_name.as_str()).collect();
        assert_eq!(
            trans_names,
            BTreeSet::from(["serde", "itoa", "shared-kit", "local-lib"])
        );

        // Owned mode includes owned-org git deps AND out-of-workspace local path deps.
        let mut owned_opts = rust_opts(DepsMode::Owned);
        owned_opts.owned_orgs = vec!["OnixResearch".to_owned()];
        let owned =
            parse_cargo_metadata_deps("app", SAMPLE_CARGO_METADATA, &roots, &owned_opts).unwrap();
        let owned_names: Vec<(&str, DepDepth)> = owned
            .iter()
            .map(|d| (d.package_name.as_str(), d.depth))
            .collect();
        assert_eq!(
            owned_names,
            vec![
                ("shared-kit", DepDepth::OwnedFirstParty),
                ("local-lib", DepDepth::OwnedFirstParty),
            ]
        );
    }

    #[test]
    fn merge_resolved_deps_deduplicates_promotes_depth_and_disambiguates_collisions() {
        let mk = |repo: &str, name: &str, ver: &str, root: &str, depth: DepDepth, key: &str| {
            ResolvedDep {
                repo_id: format!("dep:cargo:{name}@{ver}"),
                package_name: name.to_owned(),
                version: Some(ver.to_owned()),
                ecosystem: DepEcosystem::Cargo,
                depth,
                root_dir: PathBuf::from(root),
                cache_key: key.to_owned(),
                used_by: BTreeSet::from([repo.to_owned()]),
            }
        };

        let first_party = BTreeSet::from([
            "repo-a".to_owned(),
            "repo-b".to_owned(),
            "owned-dup".to_owned(),
        ]);
        let merged = merge_resolved_deps(
            vec![
                mk(
                    "repo-a",
                    "serde",
                    "1.0.0",
                    "/src/serde-1",
                    DepDepth::Transitive,
                    "k1",
                ),
                mk(
                    "repo-b",
                    "serde",
                    "1.0.0",
                    "/src/serde-1",
                    DepDepth::Direct,
                    "k1",
                ),
                // Distinct root with same (name, version) triggers deterministic disambiguation.
                mk(
                    "repo-b",
                    "serde",
                    "1.0.0",
                    "/alt/serde-1",
                    DepDepth::Direct,
                    "k2",
                ),
                // Owned dep whose name collides with a first-party repo name.
                mk(
                    "repo-a",
                    "owned-dup",
                    "0.1.0",
                    "/ext/owned-dup",
                    DepDepth::OwnedFirstParty,
                    "k3",
                ),
                // Nix input referenced by two repos under different aliases -> canonical min name.
                ResolvedDep {
                    repo_id: "dep:nix:nixpkgs-unstable@aaaa".to_owned(),
                    package_name: "nixpkgs-unstable".to_owned(),
                    version: Some("aaaa".to_owned()),
                    ecosystem: DepEcosystem::Nix,
                    depth: DepDepth::Transitive,
                    root_dir: PathBuf::from("/nix/store/abc-source"),
                    cache_key: "nix:nixpkgs-unstable:1".to_owned(),
                    used_by: BTreeSet::from(["repo-b".to_owned()]),
                },
                ResolvedDep {
                    repo_id: "dep:nix:nixpkgs@aaaa".to_owned(),
                    package_name: "nixpkgs".to_owned(),
                    version: Some("aaaa".to_owned()),
                    ecosystem: DepEcosystem::Nix,
                    depth: DepDepth::Direct,
                    root_dir: PathBuf::from("/nix/store/abc-source"),
                    cache_key: "nix:nixpkgs:1".to_owned(),
                    used_by: BTreeSet::from(["repo-a".to_owned()]),
                },
            ],
            &first_party,
        );

        assert_eq!(merged.len(), 4);
        // Sorted deterministically by repo_id.
        let ids: Vec<&str> = merged.iter().map(|d| d.repo_id.as_str()).collect();
        let mut sorted_ids = ids.clone();
        sorted_ids.sort();
        assert_eq!(ids, sorted_ids);
        // All repo_ids are unique and never collide with first-party names.
        let unique: BTreeSet<&str> = ids.iter().copied().collect();
        assert_eq!(unique.len(), 4);
        assert!(!unique.contains("owned-dup"));

        let serde_main = merged
            .iter()
            .find(|d| d.root_dir == Path::new("/src/serde-1"))
            .unwrap();
        assert_eq!(serde_main.depth, DepDepth::Direct);
        assert_eq!(
            serde_main.used_by,
            BTreeSet::from(["repo-a".to_owned(), "repo-b".to_owned()])
        );

        let nix_dep = merged
            .iter()
            .find(|d| d.ecosystem == DepEcosystem::Nix)
            .unwrap();
        assert_eq!(nix_dep.package_name, "nixpkgs");
        assert_eq!(nix_dep.depth, DepDepth::Direct);
        assert_eq!(nix_dep.repo_id, "dep:nix:nixpkgs@aaaa");
        assert_eq!(
            nix_dep.used_by,
            BTreeSet::from(["repo-a".to_owned(), "repo-b".to_owned()])
        );
    }

    #[test]
    fn parse_flake_lock_and_map_archive_paths_handle_follows_and_owned_orgs() {
        let lock = r#"{
          "nodes": {
            "root": {
              "inputs": {
                "nixpkgs": "nixpkgs",
                "crane": "crane"
              }
            },
            "crane": {
              "inputs": {
                "nixpkgs": ["nixpkgs"],
                "flake-utils": "flake-utils"
              },
              "locked": {
                "narHash": "sha256-crane111=",
                "owner": "OnixResearch",
                "repo": "crane-fork",
                "rev": "11223344556677889900",
                "type": "github"
              }
            },
            "flake-utils": {
              "locked": {
                "narHash": "sha256-utils222=",
                "owner": "numtide",
                "repo": "flake-utils",
                "rev": "aabbccddeeff00112233",
                "type": "github"
              }
            },
            "nixpkgs": {
              "locked": {
                "narHash": "sha256-pkgs333=",
                "owner": "NixOS",
                "repo": "nixpkgs",
                "rev": "ffeeddccbbaa99887766",
                "type": "github"
              }
            }
          },
          "root": "root",
          "version": 7
        }"#;

        let archive = r#"{
          "path": "/nix/store/000-root-source",
          "inputs": {
            "nixpkgs": { "path": "/nix/store/111-nixpkgs-source", "inputs": {} },
            "crane": {
              "path": "/nix/store/222-crane-source",
              "inputs": {
                "nixpkgs": { "path": "/nix/store/111-nixpkgs-source", "inputs": {} },
                "flake-utils": { "path": "/nix/store/333-utils-source", "inputs": {} }
              }
            }
          }
        }"#;

        let mut opts = DepResolveOptions {
            mode: DepsMode::Transitive,
            offline: true,
            require_locked: false,
            owned_orgs: vec!["OnixResearch".to_owned()],
            languages: BTreeSet::from([SourceLanguage::Nix]),
        };
        let all = parse_flake_lock_inputs(lock, &opts).unwrap();
        assert_eq!(all.len(), 3);
        let by_key: BTreeMap<&str, &FlakeLockInput> =
            all.iter().map(|i| (i.node_key.as_str(), i)).collect();
        assert_eq!(by_key["crane"].depth, DepDepth::OwnedFirstParty);
        assert_eq!(by_key["crane"].package_name, "crane-fork");
        assert_eq!(by_key["crane"].version.as_deref(), Some("112233445566"));
        assert_eq!(by_key["nixpkgs"].depth, DepDepth::Direct);
        assert_eq!(by_key["flake-utils"].depth, DepDepth::Transitive);

        // Owned mode returns only OnixResearch/crane-fork.
        opts.mode = DepsMode::Owned;
        let owned = parse_flake_lock_inputs(lock, &opts).unwrap();
        assert_eq!(owned.len(), 1);
        assert_eq!(owned[0].node_key, "crane");

        // Archive path mapping maps every node key accurately.
        let paths = map_flake_archive_paths(lock, archive).unwrap();
        assert_eq!(
            paths.get("nixpkgs"),
            Some(&PathBuf::from("/nix/store/111-nixpkgs-source"))
        );
        assert_eq!(
            paths.get("crane"),
            Some(&PathBuf::from("/nix/store/222-crane-source"))
        );
        assert_eq!(
            paths.get("flake-utils"),
            Some(&PathBuf::from("/nix/store/333-utils-source"))
        );
    }

    #[test]
    fn parse_unit2nix_plan_handles_v2_schema_and_skips_stdlib_and_test_only() {
        let dir = TempDir::new("u2n");
        let reg_idx = dir.0.join("registry-idx");
        let helper_dir = reg_idx.join("helper-1.2.3");
        fs::create_dir_all(&helper_dir).unwrap();
        fs::write(
            helper_dir.join("Cargo.toml"),
            "[package]\nname = \"helper\"\nversion = \"1.2.3\"\n",
        )
        .unwrap();

        let ext_local = dir.0.join("ext-local");
        fs::create_dir_all(&ext_local).unwrap();
        fs::write(
            ext_local.join("Cargo.toml"),
            "[package]\nname = \"ext-local\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();

        let repo_dir = dir.0.join("repo");
        fs::create_dir_all(&repo_dir).unwrap();

        let plan = format!(
            r#"{{
              "version": 2,
              "workspaceMembers": {{ "app": "app-id" }},
              "crates": {{
                "app-id": {{
                  "crateName": "app",
                  "version": "0.1.0",
                  "source": {{ "type": "local", "path": "." }},
                  "dependencies": [
                    {{ "packageId": "helper-id", "externCrateName": "helper" }},
                    {{ "packageId": "ext-id", "externCrateName": "ext_local" }},
                    {{ "packageId": "core-id", "externCrateName": "core" }},
                    {{ "packageId": "testonly-id", "externCrateName": "testonly" }}
                  ]
                }},
                "helper-id": {{
                  "crateName": "helper",
                  "version": "1.2.3",
                  "source": {{ "type": "crates-io" }},
                  "dependencies": []
                }},
                "ext-id": {{
                  "crateName": "ext-local",
                  "version": "0.1.0",
                  "source": {{ "type": "local", "path": "{}" }},
                  "dependencies": []
                }},
                "core-id": {{
                  "crateName": "core",
                  "version": "1.92.0",
                  "source": {{ "type": "stdlib", "path": "library/core" }},
                  "dependencies": []
                }},
                "testonly-id": {{
                  "crateName": "testonly",
                  "version": "0.1.0",
                  "testOnly": true,
                  "source": {{ "type": "crates-io" }},
                  "dependencies": []
                }}
              }}
            }}"#,
            ext_local.display()
        );
        assert!(is_valid_unit2nix_v2_plan(&plan));
        assert!(!is_valid_unit2nix_v2_plan(r#"{"version": 1}"#));

        let deps = parse_unit2nix_plan_deps(
            "repo",
            &plan,
            &repo_dir,
            std::slice::from_ref(&repo_dir),
            &[reg_idx],
            &rust_opts(DepsMode::Direct),
        )
        .unwrap();
        let names: BTreeSet<&str> = deps.iter().map(|d| d.package_name.as_str()).collect();
        assert_eq!(names, BTreeSet::from(["helper", "ext-local"]));
    }

    #[test]
    fn validate_roots_reject_unsafe_paths_and_symlinks() {
        let dir = TempDir::new("safety");
        let real_dep = dir.0.join("real-dep");
        fs::create_dir_all(&real_dep).unwrap();
        fs::write(
            real_dep.join("Cargo.toml"),
            "[package]\nname = \"real-dep\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();

        let canonical = validate_cargo_dep_root(&real_dep, None).unwrap();
        assert_eq!(canonical, fs::canonicalize(&real_dep).unwrap());

        // Refuse $HOME match and filesystem root.
        let home_err = validate_cargo_dep_root(&real_dep, Some(&canonical)).unwrap_err();
        assert!(home_err.contains("$HOME"), "{home_err}");
        let root_err = validate_cargo_dep_root(Path::new("/"), None).unwrap_err();
        assert!(!root_err.is_empty());

        // Refuse Nix path outside /nix/store.
        let nix_err = validate_nix_dep_root(&real_dep).unwrap_err();
        assert!(nix_err.contains("/nix/store"), "{nix_err}");

        #[cfg(unix)]
        {
            let linked = dir.0.join("linked-dep");
            std::os::unix::fs::symlink(&real_dep, &linked).unwrap();
            let err = validate_cargo_dep_root(&linked, None).unwrap_err();
            assert!(err.contains("symlinked"), "{err}");
        }
    }

    #[test]
    fn resolve_dependencies_live_cargo_workspace_with_local_path_deps() {
        let dir = TempDir::new("live-cargo");

        // External local path dependency (outside workspace).
        let ext_lib = dir.0.join("OnixResearch").join("ext_util");
        fs::create_dir_all(ext_lib.join("src")).unwrap();
        fs::write(
            ext_lib.join("Cargo.toml"),
            "[package]\nname = \"ext_util\"\nversion = \"0.2.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(
            ext_lib.join("src/lib.rs"),
            "pub fn helper(x: u32) -> u32 { x.wrapping_add(1) }\n",
        )
        .unwrap();

        // Transitive local path dependency of ext_util.
        let trans_lib = dir.0.join("third_party").join("trans_leaf");
        fs::create_dir_all(trans_lib.join("src")).unwrap();
        fs::write(
            trans_lib.join("Cargo.toml"),
            "[package]\nname = \"trans_leaf\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(
            trans_lib.join("src/lib.rs"),
            "pub fn leaf(x: u32) -> u32 { x.wrapping_mul(2) }\n",
        )
        .unwrap();
        fs::write(
            ext_lib.join("Cargo.toml"),
            format!(
                "[package]\nname = \"ext_util\"\nversion = \"0.2.0\"\nedition = \"2021\"\n\n[dependencies]\ntrans_leaf = {{ path = \"{}\" }}\n",
                trans_lib.display()
            ),
        )
        .unwrap();

        // First-party Cargo workspace with 2 members depending on ext_util.
        let ws = dir.0.join("my_app");
        fs::create_dir_all(ws.join("crates/core/src")).unwrap();
        fs::create_dir_all(ws.join("crates/cli/src")).unwrap();
        fs::write(
            ws.join("Cargo.toml"),
            "[workspace]\nmembers = [\"crates/core\", \"crates/cli\"]\nresolver = \"2\"\n",
        )
        .unwrap();
        fs::write(
            ws.join("crates/core/Cargo.toml"),
            format!(
                "[package]\nname = \"app_core\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\next_util = {{ path = \"{}\" }}\n",
                ext_lib.display()
            ),
        )
        .unwrap();
        fs::write(
            ws.join("crates/core/src/lib.rs"),
            "pub fn core_fn() -> u32 { ext_util::helper(1) }\n",
        )
        .unwrap();
        fs::write(
            ws.join("crates/cli/Cargo.toml"),
            "[package]\nname = \"app_cli\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\napp_core = { path = \"../core\" }\n",
        )
        .unwrap();
        fs::write(
            ws.join("crates/cli/src/lib.rs"),
            "pub fn cli_fn() -> u32 { app_core::core_fn() }\n",
        )
        .unwrap();

        // Direct mode resolves ext_util only (never app_core/app_cli, never trans_leaf).
        let direct = resolve_dependencies(
            &[("my_app".to_owned(), ws.clone())],
            &DepResolveOptions {
                mode: DepsMode::Direct,
                offline: true,
                require_locked: false,
                owned_orgs: Vec::new(),
                languages: BTreeSet::from([SourceLanguage::Rust]),
            },
        )
        .unwrap();
        assert_eq!(direct.cargo_metadata_json.len(), 1);
        assert_eq!(direct.cargo_metadata_json[0].0, "my_app");
        assert_eq!(direct.deps.len(), 1);
        assert_eq!(direct.deps[0].package_name, "ext_util");
        assert_eq!(direct.deps[0].depth, DepDepth::Direct);
        assert_eq!(direct.deps[0].repo_id, "dep:cargo:ext_util@0.2.0");
        assert_eq!(direct.deps[0].root_dir, fs::canonicalize(&ext_lib).unwrap());
        assert_eq!(
            direct.deps[0].used_by,
            BTreeSet::from(["my_app".to_owned()])
        );

        // Transitive mode with owned_orgs = ["OnixResearch"] promotes ext_util to OwnedFirstParty
        // and includes trans_leaf as Transitive.
        let transitive = resolve_dependencies(
            &[("my_app".to_owned(), ws.clone())],
            &DepResolveOptions {
                mode: DepsMode::Transitive,
                offline: true,
                require_locked: false,
                owned_orgs: vec!["OnixResearch".to_owned()],
                languages: BTreeSet::from([SourceLanguage::Rust]),
            },
        )
        .unwrap();
        assert_eq!(transitive.deps.len(), 2);
        let by_name: BTreeMap<&str, &ResolvedDep> = transitive
            .deps
            .iter()
            .map(|d| (d.package_name.as_str(), d))
            .collect();
        assert_eq!(by_name["ext_util"].depth, DepDepth::OwnedFirstParty);
        assert_eq!(by_name["ext_util"].repo_id, "ext_util");
        assert_eq!(by_name["trans_leaf"].depth, DepDepth::Transitive);
        assert_eq!(by_name["trans_leaf"].repo_id, "dep:cargo:trans_leaf@0.1.0");

        // Including ext_util as a first-party repo excludes it from resolved deps!
        let both_first_party = resolve_dependencies(
            &[
                ("my_app".to_owned(), ws.clone()),
                ("ext_util".to_owned(), ext_lib.clone()),
            ],
            &DepResolveOptions {
                mode: DepsMode::Direct,
                offline: true,
                require_locked: false,
                owned_orgs: Vec::new(),
                languages: BTreeSet::from([SourceLanguage::Rust]),
            },
        )
        .unwrap();
        let dep_names: BTreeSet<&str> = both_first_party
            .deps
            .iter()
            .map(|d| d.package_name.as_str())
            .collect();
        assert!(!dep_names.contains("ext_util"));
        assert!(dep_names.contains("trans_leaf"));

        // Default options (DepsMode::None) returns empty without invoking cargo.
        let none = resolve_dependencies(
            &[("my_app".to_owned(), ws.clone())],
            &DepResolveOptions::default(),
        )
        .unwrap();
        assert!(none.deps.is_empty());
        assert!(none.cargo_metadata_json.is_empty());

        // Existing Cargo.lock is preserved byte-identically (--locked) and checked-in
        // unit2nix v2 build-plan.json is surfaced in unit2nix_plans.
        let lock_before = fs::read(ws.join("Cargo.lock")).unwrap();
        let u2n_plan = r#"{"version":2,"workspaceMembers":{"app_core":"app_core"},"crates":{}}"#;
        fs::write(ws.join("build-plan.json"), u2n_plan).unwrap();
        let locked_res = resolve_dependencies(
            &[("my_app".to_owned(), ws.clone())],
            &DepResolveOptions {
                mode: DepsMode::Direct,
                offline: true,
                require_locked: true,
                owned_orgs: Vec::new(),
                languages: BTreeSet::from([SourceLanguage::Rust]),
            },
        )
        .unwrap();
        assert_eq!(fs::read(ws.join("Cargo.lock")).unwrap(), lock_before);
        assert_eq!(
            locked_res.unit2nix_plans,
            vec![("my_app".to_owned(), u2n_plan.to_owned())]
        );
    }

    #[test]
    fn resolve_dependencies_promotes_out_of_tree_path_dep_via_offline_git_origin() {
        let dir = TempDir::new("git-origin");
        let stealth = dir.0.join("neutral-checkout");
        fs::create_dir_all(stealth.join("src")).unwrap();
        fs::write(
            stealth.join("Cargo.toml"),
            "[package]\nname = \"stealth_lib\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(stealth.join("src/lib.rs"), "pub fn ping() -> u32 { 42 }\n").unwrap();

        let git_ok = Command::new("git")
            .arg("-C")
            .arg(&stealth)
            .args(["init", "--quiet"])
            .status()
            .is_ok_and(|s| s.success());
        if !git_ok {
            return;
        }
        let remote_ok = Command::new("git")
            .arg("-C")
            .arg(&stealth)
            .args([
                "remote",
                "add",
                "origin",
                "git@github.com:OnixResearch/stealth_lib.git",
            ])
            .status()
            .is_ok_and(|s| s.success());
        assert!(remote_ok);

        let app = dir.0.join("consumer");
        fs::create_dir_all(app.join("src")).unwrap();
        fs::write(
            app.join("Cargo.toml"),
            format!(
                "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nstealth_lib = {{ path = \"{}\" }}\n",
                stealth.display()
            ),
        )
        .unwrap();
        fs::write(
            app.join("src/lib.rs"),
            "pub fn run() -> u32 { stealth_lib::ping() }\n",
        )
        .unwrap();

        let resolved = resolve_dependencies(
            &[("consumer".to_owned(), app)],
            &DepResolveOptions {
                mode: DepsMode::Direct,
                offline: true,
                require_locked: false,
                owned_orgs: vec!["OnixResearch".to_owned()],
                languages: BTreeSet::from([SourceLanguage::Rust]),
            },
        )
        .unwrap();
        assert_eq!(resolved.deps.len(), 1);
        assert_eq!(resolved.deps[0].package_name, "stealth_lib");
        assert_eq!(resolved.deps[0].depth, DepDepth::OwnedFirstParty);
        assert_eq!(resolved.deps[0].repo_id, "stealth_lib");
    }

    #[test]
    fn resolve_dependencies_parses_lake_manifest_direct_transitive_and_owned() {
        let dir = TempDir::new("lake-manifest-deps");
        let app = dir.0.join("vermilion_demo");
        let pkg_smt = app.join(".lake/packages/smt");
        let pkg_aesop = app.join(".lake/packages/aesop");
        let pkg_owned = app.join(".lake/packages/onix_vstd");
        for p in [&pkg_smt, &pkg_aesop, &pkg_owned] {
            fs::create_dir_all(p).unwrap();
            fs::write(p.join("Lib.lean"), "def helper (x : Nat) : Nat := x + 1\n").unwrap();
        }
        fs::write(
            app.join("lake-manifest.json"),
            serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {
                        "type": "git",
                        "name": "smt",
                        "url": "https://github.com/ufmg-smite/lean-smt",
                        "rev": "abcdef1234567890",
                        "inherited": false
                    },
                    {
                        "type": "git",
                        "name": "aesop",
                        "url": "https://github.com/leanprover-community/aesop",
                        "rev": "1122334455667788",
                        "inherited": true
                    },
                    {
                        "type": "git",
                        "name": "onix_vstd",
                        "url": "https://github.com/OnixResearch/onix-vstd",
                        "rev": "9988776655443322",
                        "inherited": false
                    }
                ]
            })
            .to_string(),
        )
        .unwrap();

        let direct = resolve_dependencies(
            &[("vermilion_demo".to_owned(), app.clone())],
            &DepResolveOptions {
                mode: DepsMode::Direct,
                offline: true,
                require_locked: false,
                owned_orgs: vec!["OnixResearch".to_owned()],
                languages: BTreeSet::from([SourceLanguage::Lean]),
            },
        )
        .unwrap();
        assert_eq!(direct.deps.len(), 2, "{:?}", direct.deps);
        let smt = direct
            .deps
            .iter()
            .find(|d| d.package_name == "smt")
            .expect("direct lake dep smt");
        assert_eq!(smt.ecosystem, DepEcosystem::Lake);
        assert_eq!(smt.depth, DepDepth::Direct);
        assert!(smt.repo_id.starts_with("dep:lake:smt@abcdef123456"));

        let owned = direct
            .deps
            .iter()
            .find(|d| d.package_name == "onix_vstd")
            .expect("owned lake dep promoted");
        assert_eq!(owned.depth, DepDepth::OwnedFirstParty);
        assert_eq!(owned.repo_id, "onix_vstd");

        let all = resolve_dependencies(
            &[("vermilion_demo".to_owned(), app)],
            &DepResolveOptions {
                mode: DepsMode::Transitive,
                offline: true,
                require_locked: false,
                owned_orgs: vec![],
                languages: BTreeSet::from([SourceLanguage::Lean]),
            },
        )
        .unwrap();
        assert_eq!(all.deps.len(), 3, "{:?}", all.deps);
        let aesop = all
            .deps
            .iter()
            .find(|d| d.package_name == "aesop")
            .expect("transitive lake dep aesop");
        assert_eq!(aesop.depth, DepDepth::Transitive);
    }
}
