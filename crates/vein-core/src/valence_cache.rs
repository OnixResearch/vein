//! Pure, zero-I/O reader for Valence verification proof-cache artifacts
//! (`valence.verification-cache.v1`).
//!
//! Indexes verified proof receipts by `canonical_fn_blake3` and renders deterministic
//! [`ProvenanceBadges`] summaries for `vein guard` and `vein mcp`.

use std::collections::{BTreeMap, BTreeSet};

use crate::fleet_index::FleetLeafEntry;

/// Expected schema identifier for Valence proof-cache JSON files.
pub const VALENCE_CACHE_SCHEMA_V1: &str = "valence.verification-cache.v1";

/// One entry inside `valence.verification-cache.v1`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ValenceCacheEntry {
    /// Canonical normalized BLAKE3 hex digest of the verified function.
    #[serde(default)]
    pub canonical_fn_blake3: String,
    /// Verification verdict (only `"Verified"` / `"Proved"` / `"Pass"` / `"Passed"` count).
    #[serde(default)]
    pub verdict: String,
    /// Human-readable provenance badge (e.g., `"✓ Lean 4 proved"` or `"✓ Lean 4 proved · ✓ FCIS pure"`).
    #[serde(default)]
    pub provenance_badge: String,
    /// Repositories where this canonical function has been observed.
    #[serde(default)]
    pub observed_repos: Vec<String>,
}

/// Aggregated provenance badges for a canonical function BLAKE3 digest.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ProvenanceBadges {
    /// Deduplicated, deterministically ordered badge tokens (e.g. `["✓ Lean 4 proved", "✓ FCIS pure"]`).
    pub badges: Vec<String>,
    /// Number of distinct verified cache entries matching the function.
    pub verified_count: usize,
    /// Number of distinct `observed_repos` across matching verified entries.
    pub repo_count: usize,
    /// Compact single-line summary ready for CLI/MCP display.
    pub summary_line: String,
}

#[derive(serde::Deserialize)]
struct ValenceCacheWire {
    #[serde(default)]
    schema: String,
    #[serde(default)]
    entries: BTreeMap<String, ValenceCacheEntry>,
}

/// Pure, in-memory index of `valence.verification-cache.v1` receipts keyed by
/// lowercase `canonical_fn_blake3`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ValenceProofCache {
    by_fn_blake3: BTreeMap<String, Vec<(String, ValenceCacheEntry)>>,
    entry_count: usize,
}

impl ValenceProofCache {
    /// Parse a `valence.verification-cache.v1` JSON string into an indexed lookup table.
    pub fn from_json_str(json: &str) -> Result<Self, String> {
        let wire: ValenceCacheWire = serde_json::from_str(json)
            .map_err(|e| format!("failed to parse Valence proof cache JSON: {e}"))?;
        if wire.schema != VALENCE_CACHE_SCHEMA_V1 {
            return Err(format!(
                "unsupported Valence proof cache schema `{}` (expected `{VALENCE_CACHE_SCHEMA_V1}`)",
                wire.schema
            ));
        }

        let mut by_fn_blake3: BTreeMap<String, Vec<(String, ValenceCacheEntry)>> = BTreeMap::new();
        let entry_count = wire.entries.len();
        for (key_hash, entry) in wire.entries {
            let fn_hash = entry.canonical_fn_blake3.trim().to_ascii_lowercase();
            if fn_hash.is_empty() {
                continue;
            }
            by_fn_blake3
                .entry(fn_hash)
                .or_default()
                .push((key_hash, entry));
        }

        Ok(Self {
            by_fn_blake3,
            entry_count,
        })
    }

    /// Parse a `valence.verification-cache.v1` JSON byte slice.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, String> {
        let text = std::str::from_utf8(bytes)
            .map_err(|e| format!("Valence proof cache is not valid UTF-8: {e}"))?;
        Self::from_json_str(text)
    }

    /// Total number of raw entries parsed from the cache.
    pub fn entry_count(&self) -> usize {
        self.entry_count
    }

    /// Return `true` when no indexed function hashes are present.
    pub fn is_empty(&self) -> bool {
        self.by_fn_blake3.is_empty()
    }

    /// Look up aggregated verified provenance badges for a single `canonical_fn_blake3` digest.
    pub fn lookup(&self, canonical_fn_blake3: &str) -> Option<ProvenanceBadges> {
        self.lookup_any(&[canonical_fn_blake3])
    }

    /// Look up and merge verified provenance badges across candidate digests (e.g., `ast_hash`,
    /// `algo_hash`, `mir_hash`, `literal_blind_hash`), deduplicating by cache entry key.
    pub fn lookup_any(&self, hashes: &[&str]) -> Option<ProvenanceBadges> {
        let mut seen_keys: BTreeSet<&str> = BTreeSet::new();
        let mut raw_badges: BTreeSet<String> = BTreeSet::new();
        let mut repos: BTreeSet<String> = BTreeSet::new();
        let mut verified_count = 0usize;

        for raw_hash in hashes {
            let key = raw_hash.trim().to_ascii_lowercase();
            if key.is_empty() {
                continue;
            }
            let Some(entries) = self.by_fn_blake3.get(&key) else {
                continue;
            };
            for (entry_key, entry) in entries {
                if !is_verified_verdict(&entry.verdict) {
                    continue;
                }
                if !seen_keys.insert(entry_key.as_str()) {
                    continue;
                }
                verified_count += 1;
                for part in entry.provenance_badge.split('·') {
                    let trimmed = part.trim();
                    if !trimmed.is_empty() {
                        raw_badges.insert(trimmed.to_owned());
                    }
                }
                for repo in &entry.observed_repos {
                    let trimmed = repo.trim();
                    if !trimmed.is_empty() {
                        repos.insert(trimmed.to_owned());
                    }
                }
            }
        }

        if verified_count == 0 {
            return None;
        }

        let mut badges: Vec<String> = raw_badges.into_iter().collect();
        badges.sort_by(|a, b| (badge_rank(a), a.as_str()).cmp(&(badge_rank(b), b.as_str())));
        if badges.is_empty() {
            badges.push("✓ Verified".to_owned());
        }

        let repo_count = repos.len();
        let summary_line = format_summary_line(&badges, verified_count, repo_count);

        Some(ProvenanceBadges {
            badges,
            verified_count,
            repo_count,
            summary_line,
        })
    }

    /// Look up verified provenance badges matching any canonical digest on a [`FleetLeafEntry`].
    pub fn lookup_for_fleet_entry(&self, entry: &FleetLeafEntry) -> Option<ProvenanceBadges> {
        let mut candidates: Vec<&str> = Vec::with_capacity(4);
        if !entry.ast_hash.is_empty() {
            candidates.push(entry.ast_hash.as_str());
        }
        if let Some(algo) = entry.algo_hash.as_deref()
            && !algo.is_empty()
        {
            candidates.push(algo);
        }
        if let Some(mir) = entry.mir_hash.as_deref()
            && !mir.is_empty()
        {
            candidates.push(mir);
        }
        if !entry.literal_blind_hash.is_empty() {
            candidates.push(entry.literal_blind_hash.as_str());
        }
        self.lookup_any(&candidates)
    }
}

fn is_verified_verdict(verdict: &str) -> bool {
    matches!(
        verdict.trim().to_ascii_lowercase().as_str(),
        "verified" | "proved" | "pass" | "passed"
    )
}

fn badge_rank(badge: &str) -> u8 {
    let lower = badge.to_ascii_lowercase();
    if lower.contains("lean") {
        0
    } else if lower.contains("verus") || lower.contains("vermilion") {
        1
    } else if lower.contains("kani") {
        2
    } else if lower.contains("fcis") || lower.contains("pure") {
        3
    } else {
        4
    }
}

fn format_summary_line(badges: &[String], verified_count: usize, repo_count: usize) -> String {
    let joined = badges.join(" · ");
    if repo_count > 0 {
        let noun = if repo_count == 1 { "repo" } else { "repos" };
        format!("{joined} ({verified_count} verified across {repo_count} {noun})")
    } else {
        format!("{joined} ({verified_count} verified)")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_v1_cache_and_formats_badges_deterministically() {
        let json = r#"{
            "schema": "valence.verification-cache.v1",
            "entries": {
                "k1": {
                    "canonical_fn_blake3": "AAAA1111",
                    "verdict": "Verified",
                    "provenance_badge": "✓ FCIS pure",
                    "observed_repos": ["repo-b", "repo-a"]
                },
                "k2": {
                    "canonical_fn_blake3": "aaaa1111",
                    "verdict": "Verified",
                    "provenance_badge": "✓ Lean 4 proved",
                    "observed_repos": ["repo-a", "repo-c"]
                },
                "k3": {
                    "canonical_fn_blake3": "aaaa1111",
                    "verdict": "Refuted",
                    "provenance_badge": "✗ should-be-ignored",
                    "observed_repos": ["repo-bad"]
                },
                "k4": {
                    "canonical_fn_blake3": "bbbb2222",
                    "verdict": "Failed",
                    "provenance_badge": "✗ failed",
                    "observed_repos": ["repo-x"]
                }
            }
        }"#;

        let cache = ValenceProofCache::from_json_str(json).expect("parse cache");
        assert_eq!(cache.entry_count(), 4);

        let badges = cache.lookup("aaaa1111").expect("verified badges");
        assert_eq!(badges.badges, vec!["✓ Lean 4 proved", "✓ FCIS pure"]);
        assert_eq!(badges.verified_count, 2);
        assert_eq!(badges.repo_count, 3);
        assert_eq!(
            badges.summary_line,
            "✓ Lean 4 proved · ✓ FCIS pure (2 verified across 3 repos)"
        );

        // Unverified / failed hashes fail closed to None.
        assert_eq!(cache.lookup("bbbb2222"), None);
        assert_eq!(cache.lookup("missing"), None);
    }

    #[test]
    fn splits_composite_badge_and_deduplicates_across_lookup_any() {
        let json = r#"{
            "schema": "valence.verification-cache.v1",
            "entries": {
                "k1": {
                    "canonical_fn_blake3": "deadbeef",
                    "verdict": "Verified",
                    "provenance_badge": "✓ Lean 4 proved · ✓ FCIS pure",
                    "observed_repos": ["content-identity-core"]
                }
            }
        }"#;
        let cache = ValenceProofCache::from_json_str(json).expect("parse cache");
        let badges = cache
            .lookup_any(&["DEADBEEF", "deadbeef"])
            .expect("lookup_any");
        assert_eq!(badges.badges, vec!["✓ Lean 4 proved", "✓ FCIS pure"]);
        assert_eq!(badges.verified_count, 1);
        assert_eq!(badges.repo_count, 1);
        assert_eq!(
            badges.summary_line,
            "✓ Lean 4 proved · ✓ FCIS pure (1 verified across 1 repo)"
        );
    }

    #[test]
    fn rejects_wrong_schema_version() {
        let err = ValenceProofCache::from_json_str(
            r#"{"schema":"valence.verification-cache.v99","entries":{}}"#,
        )
        .expect_err("must fail closed");
        assert!(
            err.contains("unsupported Valence proof cache schema"),
            "{err}"
        );
    }
}
