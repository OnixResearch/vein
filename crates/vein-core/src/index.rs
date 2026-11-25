//! BLAKE3 5-gram shingle inverted index and cross-repo similarity scoring.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use crate::normalize::UnitKind;

/// Controls whether similarity matches must cross repository boundaries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CrossRepoPolicy {
    CrossRepoOnly,
    IncludeSameRepo,
}

/// Configuration for the structural similarity analyzer (no bare booleans).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AnalysisConfig {
    pub shingle_width: usize,
    pub min_fn_tokens: usize,
    pub min_file_tokens: usize,
    pub min_shared_shingles: usize,
    pub max_shingle_doc_freq: usize,
    pub min_jaccard: f64,
    pub min_containment: f64,
    pub min_type_repos: usize,
    pub max_matches: usize,
    pub cross_repo: CrossRepoPolicy,
}

impl Default for AnalysisConfig {
    fn default() -> Self {
        Self {
            shingle_width: 5,
            min_fn_tokens: 45,
            min_file_tokens: 150,
            min_shared_shingles: 10,
            max_shingle_doc_freq: 16,
            min_jaccard: 0.25,
            min_containment: 0.50,
            min_type_repos: 3,
            max_matches: 100,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
        }
    }
}

/// Indexed unit metadata stored in the analyzer.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct CodeUnitRef {
    pub repo: String,
    pub path: String,
    pub kind: UnitKind,
    pub symbol: String,
    pub start_line: usize,
    pub end_line: usize,
    pub line_count: usize,
    pub token_count: usize,
    pub blake3: String,
}

/// One discovered structural similarity seam between two code units.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct CloneMatch {
    pub kind: UnitKind,
    pub jaccard: f64,
    pub containment: f64,
    pub shared_shingles: usize,
    pub exact_ast_match: ExactMatchKind,
    pub left: CodeUnitRef,
    pub right: CodeUnitRef,
}

/// Explicit enum instead of a bare boolean for exact AST identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExactMatchKind {
    ExactNormalizedAst,
    NearClone,
}

/// A domain type name (`struct`, `enum`, or `trait`) independently declared across multiple repos.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct RepeatedType {
    pub name: String,
    pub repo_count: usize,
    pub repos: Vec<String>,
}

/// Full deterministic report produced by [`crate::Analyzer::finish`].
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AnalysisReport {
    pub files_indexed: usize,
    pub files_skipped_parse_error: usize,
    pub units_indexed: usize,
    pub matches: Vec<CloneMatch>,
    pub repeated_types: Vec<RepeatedType>,
}

const GENERIC_TYPE_STOPWORDS: &[&str] = &[
    "Error", "Config", "State", "Status", "Report", "Result", "Options", "Summary", "Event",
    "Context", "Entry", "Record", "Metadata", "Client", "Server", "Handler", "Builder", "Parser",
    "Token", "Value", "Schema", "Version", "Header", "Metrics", "Target", "Filter", "Query",
    "Index", "Cache", "Store", "Node", "Edge", "Graph", "Command", "Input", "Output", "Request",
    "Response", "Message", "Model", "Block", "Window", "Label",
];

/// Compute deterministic BLAKE3-based 64-bit hashes for all `width`-gram shingles.
pub fn compute_shingles(tokens: &[String], width: usize) -> HashSet<u64> {
    if tokens.len() < width || width == 0 {
        return HashSet::new();
    }
    let mut set = HashSet::with_capacity(tokens.len() - width + 1);
    for win in tokens.windows(width) {
        let mut hasher = blake3::Hasher::new();
        for tok in win {
            hasher.update(tok.as_bytes());
            hasher.update(&[0x1e]);
        }
        let hash = hasher.finalize();
        let bytes = hash.as_bytes();
        let val = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        set.insert(val);
    }
    set
}

pub fn score_index(
    units: &[CodeUnitRef],
    shingles: &[HashSet<u64>],
    type_repos: &BTreeMap<String, BTreeSet<String>>,
    files_indexed: usize,
    files_skipped_parse_error: usize,
    config: &AnalysisConfig,
) -> AnalysisReport {
    // Inverted index: shingle -> unit indices
    let mut inv: HashMap<u64, Vec<usize>> = HashMap::new();
    for (idx, set) in shingles.iter().enumerate() {
        for &h in set {
            inv.entry(h).or_default().push(idx);
        }
    }

    let mut pair_shared: HashMap<(usize, usize), usize> = HashMap::new();
    for idxs in inv.values() {
        if idxs.len() < 2 || idxs.len() > config.max_shingle_doc_freq {
            continue;
        }
        for a in 0..idxs.len() {
            let i = idxs[a];
            for &j in &idxs[(a + 1)..] {
                if units[i].kind != units[j].kind {
                    continue;
                }
                if config.cross_repo == CrossRepoPolicy::CrossRepoOnly
                    && units[i].repo == units[j].repo
                {
                    continue;
                }
                let pair = if i < j { (i, j) } else { (j, i) };
                *pair_shared.entry(pair).or_insert(0) += 1;
            }
        }
    }

    let mut matches = Vec::new();
    for ((i, j), shared) in pair_shared {
        if shared < config.min_shared_shingles {
            continue;
        }
        let len_i = shingles[i].len();
        let len_j = shingles[j].len();
        let union = len_i + len_j - shared;
        if union == 0 {
            continue;
        }
        let jaccard = shared as f64 / union as f64;
        let containment = shared as f64 / len_i.min(len_j).max(1) as f64;
        if jaccard >= config.min_jaccard || containment >= config.min_containment {
            let exact = if units[i].blake3 == units[j].blake3 {
                ExactMatchKind::ExactNormalizedAst
            } else {
                ExactMatchKind::NearClone
            };
            matches.push(CloneMatch {
                kind: units[i].kind,
                jaccard,
                containment,
                shared_shingles: shared,
                exact_ast_match: exact,
                left: units[i].clone(),
                right: units[j].clone(),
            });
        }
    }

    // Deterministic ranking: highest Jaccard, then Containment, then stable path order
    matches.sort_by(|a, b| {
        b.jaccard
            .total_cmp(&a.jaccard)
            .then_with(|| b.containment.total_cmp(&a.containment))
            .then_with(|| a.left.repo.cmp(&b.left.repo))
            .then_with(|| a.left.path.cmp(&b.left.path))
            .then_with(|| a.left.symbol.cmp(&b.left.symbol))
    });
    matches.truncate(config.max_matches);

    let mut repeated_types: Vec<RepeatedType> = type_repos
        .iter()
        .filter(|(name, repos)| {
            repos.len() >= config.min_type_repos
                && name.len() >= 5
                && !GENERIC_TYPE_STOPWORDS.contains(&name.as_str())
        })
        .map(|(name, repos)| RepeatedType {
            name: name.clone(),
            repo_count: repos.len(),
            repos: repos.iter().cloned().collect(),
        })
        .collect();
    repeated_types.sort_by(|a, b| {
        b.repo_count
            .cmp(&a.repo_count)
            .then_with(|| a.name.cmp(&b.name))
    });

    AnalysisReport {
        files_indexed,
        files_skipped_parse_error,
        units_indexed: units.len(),
        matches,
        repeated_types,
    }
}
