//! Pure Cargo workspace crate-DAG resolver.
//!
//! [`WorkspaceGraph::from_manifests`] parses already-read `Cargo.toml` contents keyed by
//! `(repo, repo-relative manifest path)` and resolves local (same-repo) dependency edges.
//! The graph answers which crate owns a file, transitive reachability, whether a new edge
//! would create a cycle, and where code shared by two crates should live.
//!
//! Zero I/O: every input is a string and every collection is ordered, so results are a
//! pure function of the manifest map.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Crate-name suffixes that conventionally mark a shared foundation crate.
const PREFERRED_SHARED_SUFFIXES: &[&str] = &["core", "common", "shared", "types"];

/// Whether `toml_text` (a `Cargo.toml` file) declares a `[workspace]` table.
pub fn manifest_declares_workspace(toml_text: &str) -> bool {
    toml::from_str::<toml::Table>(toml_text)
        .ok()
        .is_some_and(|table| table.get("workspace").is_some_and(toml::Value::is_table))
}

/// One package declared by a `Cargo.toml` inside a repository.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct WorkspaceCrate {
    pub name: String,
    pub repo: String,
    /// Repository-relative manifest path, e.g. `crates/foo/Cargo.toml`.
    pub manifest_path: String,
    /// Repository-relative crate directory with a trailing `/`, or `""` at the repo root.
    pub root_prefix: String,
    /// Sorted names of same-repo crates this crate depends on (normal dependencies).
    pub local_deps: Vec<String>,
}

/// Where code duplicated across two crates of one repository should be extracted to.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "recommendation", rename_all = "kebab-case")]
pub enum SharedCrateRecommendation {
    /// Both crates already depend on an existing workspace crate (preferring `*-core` / `*-common`).
    ExistingCommonDependency {
        target_crate: String,
        target_root: String,
    },
    /// One crate can depend on the other without creating a cycle.
    SafeDependencyAddition {
        target_crate: String,
        target_root: String,
        crates_needing_dep: Vec<String>,
    },
    /// Extracting between these crates requires creating a new shared leaf crate.
    NewSharedCrateNeeded {
        suggested_name: String,
        reason: String,
    },
}

/// Local dependency edges and file ownership for every crate of every repository.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WorkspaceGraph {
    /// Keyed by `(repo, crate name)`.
    crates: BTreeMap<(String, String), WorkspaceCrate>,
    /// Crates with `[[bin]]` targets, no `[lib]` table, and no local dependents: they
    /// cannot host shared code because nothing can depend on them.
    binary_only: BTreeSet<(String, String)>,
}

/// A dependency as written in a manifest, before resolution against the member set.
struct RawDependency {
    package: String,
    path: Option<String>,
    workspace: bool,
}

/// A parsed package before its dependencies are resolved.
struct RawCrate {
    krate: WorkspaceCrate,
    deps: Vec<RawDependency>,
    declares_bins_without_lib: bool,
}

impl WorkspaceGraph {
    /// Build the graph from `(repo, rel_path) -> Cargo.toml contents`.
    ///
    /// Entries whose path does not end in `Cargo.toml`, that fail to parse, or that declare
    /// no `[package].name` (virtual workspace roots) are ignored. When two manifests in one
    /// repo declare the same package name, the lexicographically first path wins.
    pub fn from_manifests(manifests: &BTreeMap<(String, String), String>) -> Self {
        let mut raw: BTreeMap<(String, String), RawCrate> = BTreeMap::new();
        for ((repo, rel_path), text) in manifests {
            let Some(parsed) = parse_manifest(repo, rel_path, text) else {
                continue;
            };
            raw.entry((repo.clone(), parsed.krate.name.clone()))
                .or_insert(parsed);
        }

        let mut graph = Self::default();
        for (key, entry) in &raw {
            let mut local: BTreeSet<String> = BTreeSet::new();
            for dep in &entry.deps {
                if let Some(target) = resolve_local_dep(&raw, &entry.krate, dep)
                    && target != entry.krate.name
                {
                    local.insert(target);
                }
            }
            let mut krate = entry.krate.clone();
            krate.local_deps = local.into_iter().collect();
            graph.crates.insert(key.clone(), krate);
        }

        let depended_on: BTreeSet<(&str, &str)> = graph
            .crates
            .values()
            .flat_map(|c| c.local_deps.iter().map(|d| (c.repo.as_str(), d.as_str())))
            .collect();
        graph.binary_only = raw
            .iter()
            .filter(|((repo, name), entry)| {
                entry.declares_bins_without_lib
                    && !depended_on.contains(&(repo.as_str(), name.as_str()))
            })
            .map(|(key, _)| key.clone())
            .collect();
        graph
    }

    /// Every resolved crate, ordered by `(repo, name)`.
    pub fn crates(&self) -> impl Iterator<Item = &WorkspaceCrate> {
        self.crates.values()
    }

    /// Look up a crate by repository and package name.
    pub fn get(&self, repo: &str, name: &str) -> Option<&WorkspaceCrate> {
        self.crates.get(&(repo.to_owned(), name.to_owned()))
    }

    /// The crate whose directory most specifically contains `rel_path` (longest
    /// matching `root_prefix`).
    pub fn crate_for_file(&self, repo: &str, rel_path: &str) -> Option<&WorkspaceCrate> {
        self.crates
            .values()
            .filter(|c| c.repo == repo)
            .filter(|c| rel_path.starts_with(&c.root_prefix))
            .max_by_key(|c| c.root_prefix.len())
    }

    /// Whether `from` reaches `to` through one or more local dependency edges.
    pub fn depends_on(&self, repo: &str, from: &str, to: &str) -> bool {
        self.transitive_deps(repo, from).contains(to)
    }

    /// Whether adding the edge `from -> to` would make the crate graph cyclic.
    pub fn would_create_cycle(&self, repo: &str, from: &str, to: &str) -> bool {
        let mut adj: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for krate in self.crates.values().filter(|c| c.repo == repo) {
            let entry = adj.entry(krate.name.as_str()).or_default();
            for dep in &krate.local_deps {
                entry.insert(dep.as_str());
            }
        }
        crate::extract::adj_would_create_cycle(&adj, &from, &to)
    }

    /// Recommend where code duplicated between the crates owning `left_path` and
    /// `right_path` should be extracted. `None` when either file has no owning crate or
    /// both files belong to the same crate.
    pub fn recommend_shared_crate(
        &self,
        repo: &str,
        left_path: &str,
        right_path: &str,
    ) -> Option<SharedCrateRecommendation> {
        let left = self.crate_for_file(repo, left_path)?;
        let right = self.crate_for_file(repo, right_path)?;
        if left.name == right.name {
            return None;
        }
        let left_deps = self.transitive_deps(repo, &left.name);
        let right_deps = self.transitive_deps(repo, &right.name);

        if let Some(common) = left_deps
            .intersection(&right_deps)
            .filter_map(|name| self.get(repo, name))
            .min_by_key(|c| (preference_rank(&c.name), c.name.as_str()))
        {
            return Some(SharedCrateRecommendation::ExistingCommonDependency {
                target_crate: common.name.clone(),
                target_root: common.root_prefix.clone(),
            });
        }
        for (dependent_deps, target) in [(&left_deps, right), (&right_deps, left)] {
            if dependent_deps.contains(&target.name) {
                return Some(SharedCrateRecommendation::SafeDependencyAddition {
                    target_crate: target.name.clone(),
                    target_root: target.root_prefix.clone(),
                    crates_needing_dep: Vec::new(),
                });
            }
        }

        // Neither crate reaches the other, so a new edge in either direction is acyclic;
        // the target only has to be a library something can depend on.
        let target = [(right, left, &right_deps), (left, right, &left_deps)]
            .into_iter()
            .filter(|(target, _, _)| self.is_library(repo, &target.name))
            .min_by_key(|(target, _, deps)| {
                (
                    preference_rank(&target.name),
                    deps.len(),
                    target.name.as_str(),
                )
            });
        Some(match target {
            Some((target, dependent, _)) => SharedCrateRecommendation::SafeDependencyAddition {
                target_crate: target.name.clone(),
                target_root: target.root_prefix.clone(),
                crates_needing_dep: vec![dependent.name.clone()],
            },
            None => SharedCrateRecommendation::NewSharedCrateNeeded {
                suggested_name: format!("{repo}-shared"),
                reason: format!(
                    "`{}` and `{}` share no local dependency and both are binary-only crates, \
                     so neither can depend on the other",
                    left.name, right.name
                ),
            },
        })
    }

    /// Whether `(repo, name)` can be depended upon as a library crate.
    pub fn is_library(&self, repo: &str, name: &str) -> bool {
        !self
            .binary_only
            .contains(&(repo.to_owned(), name.to_owned()))
    }

    /// Every crate reachable from `from` through one or more edges (deterministic BFS).
    fn transitive_deps(&self, repo: &str, from: &str) -> BTreeSet<String> {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut queue: VecDeque<&str> = VecDeque::from([from]);
        while let Some(current) = queue.pop_front() {
            let Some(krate) = self.get(repo, current) else {
                continue;
            };
            for dep in &krate.local_deps {
                if seen.insert(dep.clone()) {
                    queue.push_back(dep);
                }
            }
        }
        seen
    }
}

/// `0` for conventional shared-foundation names (`core`, `*-core`, `*_common`, ...), else `1`.
pub(crate) fn preference_rank(name: &str) -> u8 {
    let preferred = PREFERRED_SHARED_SUFFIXES.iter().any(|suffix| {
        name == *suffix
            || name
                .strip_suffix(suffix)
                .is_some_and(|stem| stem.ends_with('-') || stem.ends_with('_'))
    });
    u8::from(!preferred)
}

fn parse_manifest(repo: &str, rel_path: &str, text: &str) -> Option<RawCrate> {
    let root_prefix = if rel_path == "Cargo.toml" {
        String::new()
    } else {
        rel_path.strip_suffix("/Cargo.toml")?.to_owned() + "/"
    };
    let manifest: toml::Table = text.parse().ok()?;
    let name = manifest
        .get("package")?
        .as_table()?
        .get("name")?
        .as_str()?
        .to_owned();

    let mut dep_tables: Vec<&toml::Table> = Vec::new();
    if let Some(table) = manifest.get("dependencies").and_then(toml::Value::as_table) {
        dep_tables.push(table);
    }
    if let Some(targets) = manifest.get("target").and_then(toml::Value::as_table) {
        dep_tables.extend(
            targets
                .values()
                .filter_map(|t| t.get("dependencies")?.as_table()),
        );
    }
    let deps = dep_tables
        .into_iter()
        .flat_map(|table| table.iter())
        .filter_map(|(key, spec)| {
            let spec = spec.as_table()?;
            Some(RawDependency {
                package: spec
                    .get("package")
                    .and_then(toml::Value::as_str)
                    .unwrap_or(key)
                    .to_owned(),
                path: spec
                    .get("path")
                    .and_then(toml::Value::as_str)
                    .map(str::to_owned),
                workspace: spec.get("workspace").and_then(toml::Value::as_bool) == Some(true),
            })
        })
        .collect();
    let declares_bins_without_lib = manifest
        .get("bin")
        .and_then(toml::Value::as_array)
        .is_some_and(|bins| !bins.is_empty())
        && !manifest.contains_key("lib");

    Some(RawCrate {
        krate: WorkspaceCrate {
            name,
            repo: repo.to_owned(),
            manifest_path: rel_path.to_owned(),
            root_prefix,
            local_deps: Vec::new(),
        },
        deps,
        declares_bins_without_lib,
    })
}

/// Resolve a dependency to a same-repo crate name: path dependencies by directory,
/// `workspace = true` dependencies by package name.
fn resolve_local_dep(
    raw: &BTreeMap<(String, String), RawCrate>,
    owner: &WorkspaceCrate,
    dep: &RawDependency,
) -> Option<String> {
    let in_repo = raw
        .iter()
        .filter(|((repo, _), _)| *repo == owner.repo)
        .map(|(_, entry)| &entry.krate);
    if let Some(path) = &dep.path {
        let target_dir = join_relative(&owner.root_prefix, path)?;
        return in_repo
            .filter(|c| c.root_prefix == target_dir)
            .map(|c| c.name.clone())
            .next();
    }
    if dep.workspace {
        return in_repo
            .filter(|c| c.name == dep.package)
            .map(|c| c.name.clone())
            .next();
    }
    None
}

/// Lexically join `base` (a `root_prefix`) with a relative `path`, returning a
/// `root_prefix`-shaped directory (`""` or ending in `/`). `None` for absolute paths or
/// paths escaping the repository root.
pub(crate) fn join_relative(base: &str, path: &str) -> Option<String> {
    if path.starts_with('/') || path.contains('\\') {
        return None;
    }
    let mut parts: Vec<&str> = base.split('/').filter(|p| !p.is_empty()).collect();
    for segment in path.split('/') {
        match segment {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            other => parts.push(other),
        }
    }
    Some(parts.iter().map(|p| format!("{p}/")).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn manifests(repo: &str, entries: &[(&str, &str)]) -> BTreeMap<(String, String), String> {
        entries
            .iter()
            .map(|(path, text)| ((repo.to_owned(), (*path).to_owned()), (*text).to_owned()))
            .collect()
    }

    /// `app -> core`, `app -> util`, `cli -> core`; `core` uses `workspace = true`-style
    /// inheritance for a registry dependency that must not become a local edge.
    fn three_crate_workspace() -> WorkspaceGraph {
        WorkspaceGraph::from_manifests(&manifests(
            "demo",
            &[
                (
                    "Cargo.toml",
                    "[workspace]\nmembers = [\"crates/*\"]\n[workspace.dependencies]\nserde = \"1\"\n",
                ),
                (
                    "crates/app/Cargo.toml",
                    "[package]\nname = \"app\"\n[dependencies]\ncore = { path = \"../core\" }\nutil = { workspace = true }\nserde = \"1\"\n",
                ),
                (
                    "crates/cli/Cargo.toml",
                    "[package]\nname = \"cli\"\n[[bin]]\nname = \"cli\"\npath = \"src/main.rs\"\n[dependencies]\ncore = { workspace = true }\n",
                ),
                (
                    "crates/core/Cargo.toml",
                    "[package]\nname = \"core\"\n[dependencies]\nserde = { workspace = true }\n",
                ),
                ("crates/util/Cargo.toml", "[package]\nname = \"util\"\n"),
            ],
        ))
    }

    #[test]
    fn parses_members_and_local_edges() {
        let graph = three_crate_workspace();
        let names: Vec<&str> = graph.crates().map(|c| c.name.as_str()).collect();
        assert_eq!(names, ["app", "cli", "core", "util"]);
        let app = graph.get("demo", "app").unwrap();
        assert_eq!(app.local_deps, ["core", "util"]);
        assert_eq!(app.root_prefix, "crates/app/");
        assert_eq!(app.manifest_path, "crates/app/Cargo.toml");
        assert_eq!(graph.get("demo", "cli").unwrap().local_deps, ["core"]);
        assert!(graph.get("demo", "core").unwrap().local_deps.is_empty());
    }

    #[test]
    fn crate_for_file_uses_longest_prefix() {
        let graph = WorkspaceGraph::from_manifests(&manifests(
            "r",
            &[
                ("Cargo.toml", "[package]\nname = \"root\"\n"),
                ("crates/a/Cargo.toml", "[package]\nname = \"a\"\n"),
                ("crates/ab/Cargo.toml", "[package]\nname = \"ab\"\n"),
            ],
        ));
        let owner = |path: &str| graph.crate_for_file("r", path).map(|c| c.name.as_str());
        assert_eq!(owner("crates/a/src/lib.rs"), Some("a"));
        assert_eq!(owner("crates/ab/src/lib.rs"), Some("ab"));
        assert_eq!(owner("src/main.rs"), Some("root"));
        assert_eq!(graph.crate_for_file("other-repo", "src/main.rs"), None);
    }

    #[test]
    fn reachability_and_cycle_detection() {
        let graph = three_crate_workspace();
        assert!(graph.depends_on("demo", "app", "core"));
        assert!(!graph.depends_on("demo", "core", "app"));
        assert!(!graph.depends_on("demo", "cli", "util"));
        assert!(graph.would_create_cycle("demo", "core", "app"));
        assert!(graph.would_create_cycle("demo", "app", "app"));
        assert!(!graph.would_create_cycle("demo", "app", "cli"));
        assert!(!graph.would_create_cycle("demo", "util", "core"));
    }

    #[test]
    fn transitive_reachability_follows_chains() {
        let graph = WorkspaceGraph::from_manifests(&manifests(
            "r",
            &[
                (
                    "a/Cargo.toml",
                    "[package]\nname = \"a\"\n[dependencies]\nb = { path = \"../b\" }\n",
                ),
                (
                    "b/Cargo.toml",
                    "[package]\nname = \"b\"\n[dependencies]\nc = { path = \"../c\" }\n",
                ),
                ("c/Cargo.toml", "[package]\nname = \"c\"\n"),
            ],
        ));
        assert!(graph.depends_on("r", "a", "c"));
        assert!(graph.would_create_cycle("r", "c", "a"));
    }

    #[test]
    fn common_dependency_is_recommended() {
        let graph = three_crate_workspace();
        assert_eq!(
            graph.recommend_shared_crate("demo", "crates/app/src/x.rs", "crates/cli/src/main.rs"),
            Some(SharedCrateRecommendation::ExistingCommonDependency {
                target_crate: "core".to_owned(),
                target_root: "crates/core/".to_owned(),
            })
        );
    }

    #[test]
    fn preferred_suffix_beats_lexicographic_order() {
        let graph = WorkspaceGraph::from_manifests(&manifests(
            "r",
            &[
                (
                    "a/Cargo.toml",
                    "[package]\nname = \"a\"\n[dependencies]\naaa = { path = \"../aaa\" }\nr-core = { path = \"../r-core\" }\n",
                ),
                (
                    "b/Cargo.toml",
                    "[package]\nname = \"b\"\n[dependencies]\naaa = { path = \"../aaa\" }\nr-core = { path = \"../r-core\" }\n",
                ),
                ("aaa/Cargo.toml", "[package]\nname = \"aaa\"\n"),
                ("r-core/Cargo.toml", "[package]\nname = \"r-core\"\n"),
            ],
        ));
        assert_eq!(
            graph.recommend_shared_crate("r", "a/src/lib.rs", "b/src/lib.rs"),
            Some(SharedCrateRecommendation::ExistingCommonDependency {
                target_crate: "r-core".to_owned(),
                target_root: "r-core/".to_owned(),
            })
        );
    }

    #[test]
    fn existing_edge_or_acyclic_addition_is_safe() {
        let graph = three_crate_workspace();
        // app already depends on util.
        assert_eq!(
            graph.recommend_shared_crate("demo", "crates/app/src/a.rs", "crates/util/src/u.rs"),
            Some(SharedCrateRecommendation::SafeDependencyAddition {
                target_crate: "util".to_owned(),
                target_root: "crates/util/".to_owned(),
                crates_needing_dep: Vec::new(),
            })
        );
        // core and util are unrelated libraries: the preferred-suffix `core` hosts it,
        // and the result is symmetric in argument order.
        let expected = Some(SharedCrateRecommendation::SafeDependencyAddition {
            target_crate: "core".to_owned(),
            target_root: "crates/core/".to_owned(),
            crates_needing_dep: vec!["util".to_owned()],
        });
        assert_eq!(
            graph.recommend_shared_crate("demo", "crates/util/src/u.rs", "crates/core/src/c.rs"),
            expected
        );
        assert_eq!(
            graph.recommend_shared_crate("demo", "crates/core/src/c.rs", "crates/util/src/u.rs"),
            expected
        );
        // A binary-only crate can never be the target.
        assert_eq!(
            graph.recommend_shared_crate("demo", "crates/cli/src/main.rs", "crates/util/src/u.rs"),
            Some(SharedCrateRecommendation::SafeDependencyAddition {
                target_crate: "util".to_owned(),
                target_root: "crates/util/".to_owned(),
                crates_needing_dep: vec!["cli".to_owned()],
            })
        );
    }

    #[test]
    fn two_unrelated_binaries_need_a_new_shared_crate() {
        let bin =
            |name: &str| format!("[package]\nname = \"{name}\"\n[[bin]]\nname = \"{name}\"\n");
        let (a, b) = (bin("a"), bin("b"));
        let graph = WorkspaceGraph::from_manifests(&manifests(
            "fleet",
            &[("a/Cargo.toml", &a), ("b/Cargo.toml", &b)],
        ));
        match graph.recommend_shared_crate("fleet", "a/src/main.rs", "b/src/main.rs") {
            Some(SharedCrateRecommendation::NewSharedCrateNeeded {
                suggested_name,
                reason,
            }) => {
                assert_eq!(suggested_name, "fleet-shared");
                assert!(reason.contains("binary-only"), "{reason}");
            }
            other => panic!("unexpected recommendation: {other:?}"),
        }
    }

    #[test]
    fn same_crate_or_unknown_files_have_no_recommendation() {
        let graph = three_crate_workspace();
        assert_eq!(
            graph.recommend_shared_crate("demo", "crates/app/src/a.rs", "crates/app/src/b.rs"),
            None
        );
        assert_eq!(
            graph.recommend_shared_crate("demo", "scripts/x.rs", "crates/app/src/b.rs"),
            None
        );
    }

    #[test]
    fn malformed_virtual_and_escaping_manifests_are_ignored() {
        let graph = WorkspaceGraph::from_manifests(&manifests(
            "r",
            &[
                ("Cargo.toml", "[workspace]\nmembers = [\"a\"]\n"),
                (
                    "a/Cargo.toml",
                    "[package]\nname = \"a\"\n[dependencies]\nx = { path = \"../../outside\" }\nself-dep = { path = \".\" }\n",
                ),
                ("broken/Cargo.toml", "[package\nname = "),
                ("notes/Cargo.toml.bak", "[package]\nname = \"bak\"\n"),
            ],
        ));
        let names: Vec<&str> = graph.crates().map(|c| c.name.as_str()).collect();
        assert_eq!(names, ["a"]);
        assert!(graph.get("r", "a").unwrap().local_deps.is_empty());
    }

    #[test]
    fn repos_are_isolated() {
        let mut all = manifests(
            "one",
            &[(
                "a/Cargo.toml",
                "[package]\nname = \"a\"\n[dependencies]\nb = { workspace = true }\n",
            )],
        );
        all.extend(manifests(
            "two",
            &[("b/Cargo.toml", "[package]\nname = \"b\"\n")],
        ));
        let graph = WorkspaceGraph::from_manifests(&all);
        assert!(graph.get("one", "a").unwrap().local_deps.is_empty());
        assert_eq!(
            graph
                .crate_for_file("two", "b/src/lib.rs")
                .map(|c| c.repo.as_str()),
            Some("two")
        );
    }
}
