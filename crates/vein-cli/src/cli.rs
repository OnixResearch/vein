//! Command-line parsing (`clap` derive) and the resolved domain configuration.

use std::collections::BTreeSet;
use std::path::PathBuf;

use clap::{ArgGroup, Parser};
use vein_core::{CrossRepoPolicy, DepMatchScope, SourceLanguage};

use crate::deps::{DepsMode, parse_deps_mode};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputFormat {
    Human,
    Json,
    Sarif,
}

/// Top-level execution mode dispatched by `vein`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CliMode {
    Scan,
    EmitLeanDumper,
    ApplyEdits,
    BuildFleetIndex,
    FleetIndex,
    EmitNickelContracts,
    CheckSchemaDrift,
    AuditArch,
    FixAllDrift,
    CheckRustNickelDrift,
    FindAlgoEquiv,
    FindSemanticDrift,
    FindNickelDrift,
    ConsolidateAlgoEquiv,
    VerifyTripleKernel,
}

impl CliMode {
    /// Canonical CLI flag spelling for this execution mode.
    pub fn flag_name(self) -> &'static str {
        match self {
            CliMode::Scan => "default scan",
            CliMode::EmitLeanDumper => "--emit-lean-dumper",
            CliMode::ApplyEdits => "--apply-edits",
            CliMode::BuildFleetIndex => "--build-fleet-index",
            CliMode::FleetIndex => "--fleet-index",
            CliMode::EmitNickelContracts => "--emit-nickel-contracts",
            CliMode::CheckSchemaDrift => "--check-schema-drift",
            CliMode::AuditArch => "--audit-arch",
            CliMode::FixAllDrift => "--fix-all-drift",
            CliMode::CheckRustNickelDrift => "--check-rust-nickel-drift",
            CliMode::FindAlgoEquiv => "--find-algo-equiv",
            CliMode::FindSemanticDrift => "--find-semantic-drift",
            CliMode::FindNickelDrift => "--find-nickel-drift",
            CliMode::ConsolidateAlgoEquiv => "--consolidate-algo-equiv",
            CliMode::VerifyTripleKernel => "--verify-triple-kernel",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtractMode {
    Off,
    DryRun,
    Apply,
}

impl ExtractMode {
    pub fn as_str(self) -> &'static str {
        match self {
            ExtractMode::Off => "off",
            ExtractMode::DryRun => "dry-run",
            ExtractMode::Apply => "apply",
        }
    }
}

/// Iterative fixed-point extraction mode (`--fixpoint`, `--max-passes`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixpointMode {
    Off,
    Enabled { max_passes: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyMode {
    Off,
    CargoCheck,
    LakeCheck,
    TripleKernel,
    VermilionCheck,
    Auto,
    CustomCommand(String),
}

/// Whether the Rust extraction planner runs: `--extract`, `--extract-to`, or `--apply`
/// without `--extract-nickel`/`--extract-lean` request it; `--extract-nickel` or
/// `--extract-lean` alone plans only that language.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RustExtraction {
    Planned,
    Skipped,
}

/// Anti-unification of divergent same-file clones (`--parameterize`,
/// `--parameterize-closures`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParameterizeMode {
    Off,
    /// Lift differing literals into at most `max_params` parameters.
    Enabled {
        max_params: usize,
    },
    /// [`Self::Enabled`], plus lift differing operators/method calls into at most
    /// `max_params` generic closure parameters.
    WithClosures {
        max_params: usize,
    },
}

/// Method auto-extraction (`--extract-methods`, `--extract-traits`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MethodExtractionMode {
    Off,
    SameImplDelegate,
    /// [`Self::SameImplDelegate`], plus cross-struct field helpers and shared traits with
    /// default methods.
    CrossStructAndTrait,
}

/// Sub-function block auto-extraction (`--extract-blocks`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockExtractionMode {
    Off,
    /// Extract identical inner blocks of same-file functions into one private helper.
    SameFileHelpers,
}

/// Local semantic inference during extraction (`--semantic`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SemanticMode {
    Off,
    /// Type unsuffixed numeric literals from local context so they can be parameterized.
    LocalInference,
}

/// What happens to a private duplicate (`--inline-private`, `--inline-cross-file`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrivateInlineMode {
    KeepWrappers,
    InlineSingleFilePrivate,
    InlineCrossFilePrivate,
}

/// Cross-crate auto-extraction into a shared workspace crate (`--cross-crate`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrossCrateMode {
    Off,
    Enabled,
}

/// Scaffolding a new workspace shared library crate during cross-crate extraction
/// (`--create-shared-crate`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CreateSharedCrateMode {
    Off,
    Enabled,
}

/// Mechanically delegating first-party duplicates to already-direct dependencies
/// (`--delegate-deps`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepDelegationMode {
    Off,
    Enabled,
}

/// Sub-function AST block clone detection (`--blocks`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockDetection {
    Off,
    SubFunctionBlocks,
}

/// Diverging-hunk diagnostics for near clones (`--explain-diffs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiffExplanation {
    Off,
    Hunks,
}

/// Whether planned extractions must strictly reduce non-whitespace bytes (`--allow-additive`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ByteSavingsMode {
    RequireShrinkage,
    AllowAdditive,
}

/// Analysis and extraction capabilities requested on the command line.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FeatureRequests {
    pub parameterize: ParameterizeMode,
    pub method_extraction: MethodExtractionMode,
    pub inline_private: PrivateInlineMode,
    pub cross_crate: CrossCrateMode,
    pub create_shared_crate: CreateSharedCrateMode,
    pub delegate_deps: DepDelegationMode,
    pub blocks: BlockDetection,
    pub block_extraction: BlockExtractionMode,
    pub semantic: SemanticMode,
    pub explain_diffs: DiffExplanation,
    pub byte_savings: ByteSavingsMode,
}

impl FeatureRequests {
    /// Command-line spelling of every requested (non-default) capability.
    #[cfg(test)]
    pub fn requested_flags(&self) -> Vec<String> {
        let mut flags = Vec::new();
        match self.parameterize {
            ParameterizeMode::Off => {}
            ParameterizeMode::Enabled { max_params } => {
                flags.push(format!("--parameterize --max-params {max_params}"));
            }
            ParameterizeMode::WithClosures { max_params } => {
                flags.push(format!("--parameterize-closures --max-params {max_params}"));
            }
        }
        match self.method_extraction {
            MethodExtractionMode::Off => {}
            MethodExtractionMode::SameImplDelegate => flags.push("--extract-methods".to_owned()),
            MethodExtractionMode::CrossStructAndTrait => flags.push("--extract-traits".to_owned()),
        }
        match self.inline_private {
            PrivateInlineMode::KeepWrappers => {}
            PrivateInlineMode::InlineSingleFilePrivate => flags.push("--inline-private".to_owned()),
            PrivateInlineMode::InlineCrossFilePrivate => {
                flags.push("--inline-cross-file".to_owned())
            }
        }
        if self.cross_crate == CrossCrateMode::Enabled {
            flags.push("--cross-crate".to_owned());
        }
        if self.create_shared_crate == CreateSharedCrateMode::Enabled {
            flags.push("--create-shared-crate".to_owned());
        }
        if self.delegate_deps == DepDelegationMode::Enabled {
            flags.push("--delegate-deps".to_owned());
        }
        if self.blocks == BlockDetection::SubFunctionBlocks {
            flags.push("--blocks".to_owned());
        }
        if self.block_extraction == BlockExtractionMode::SameFileHelpers {
            flags.push("--extract-blocks".to_owned());
        }
        if self.semantic == SemanticMode::LocalInference {
            flags.push("--semantic".to_owned());
        }
        if self.explain_diffs == DiffExplanation::Hunks {
            flags.push("--explain-diffs".to_owned());
        }
        if self.byte_savings == ByteSavingsMode::AllowAdditive {
            flags.push("--allow-additive".to_owned());
        }
        flags
    }
}

/// Whether the incremental extraction cache is read and written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CacheMode {
    Enabled,
    Disabled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CacheOptions {
    pub mode: CacheMode,
    /// Print hit/miss statistics to stderr (`--cache-stats`).
    pub print_stats: bool,
    /// Delete the cache file before scanning (`--clear-cache`).
    pub clear_first: bool,
}

/// One `--lang` list item: a single language or every supported language.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LanguageChoice {
    All,
    One(SourceLanguage),
}

fn parse_language_choice(s: &str) -> Result<LanguageChoice, String> {
    if s.trim().eq_ignore_ascii_case("all") {
        return Ok(LanguageChoice::All);
    }
    SourceLanguage::parse_name(s)
        .map(LanguageChoice::One)
        .ok_or_else(|| {
            format!("unknown language `{s}` (expected rust, nix, nickel, python, ts, lean, nssa/noble, c, go, or all)")
        })
}

fn parse_dep_match_scope(s: &str) -> Result<DepMatchScope, String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "first-party-vs-deps" => Ok(DepMatchScope::FirstPartyVsDeps),
        "all" => Ok(DepMatchScope::IncludeDepVsDep),
        other => Err(format!(
            "unknown dependency match scope `{other}` (expected first-party-vs-deps or all)"
        )),
    }
}

/// Raw `clap` surface; converted into [`CliArgs`] so the rest of the CLI only sees
/// resolved enums instead of flag combinations.
#[derive(Debug, Parser)]
#[command(
    name = "vein",
    version,
    about = "Cross-repo structural similarity and earned-abstraction seam finder",
    args_override_self = true,
    group(
        ArgGroup::new("parameterize_any")
            .args(["parameterize", "parameterize_closures"])
            .multiple(true)
    ),
    group(
        ArgGroup::new("cert_producer")
            .args(["consolidate_algo_equiv", "emit_lean_certs"])
            .multiple(true)
    ),
    group(
        ArgGroup::new("rn_cert_mode")
            .args(["check_rust_nickel_drift", "fix_all_drift"])
            .multiple(true)
    ),
    group(
        ArgGroup::new("weaker_drift_mode")
            .args(["find_semantic_drift", "find_nickel_drift"])
            .multiple(true)
    )
)]
struct RawArgs {
    /// Emit machine-readable JSON instead of the human report.
    #[arg(long, overrides_with = "sarif")]
    json: bool,
    /// Emit SARIF 2.1.0 JSON instead of the human report.
    #[arg(long, overrides_with = "json")]
    sarif: bool,
    /// Match clones inside the same repository (default for a single repo).
    #[arg(long, overrides_with = "cross_repo_only")]
    include_same_repo: bool,
    /// Only report seams spanning different repositories (default for 2+ repos).
    #[arg(long, overrides_with = "include_same_repo")]
    cross_repo_only: bool,
    /// Plan extractions (dry-run unless `--apply`).
    #[arg(long, visible_alias = "fix")]
    extract: bool,
    /// Write planned extraction edits to disk.
    #[arg(long)]
    apply: bool,
    /// Run `--extract --apply` iteratively until a fixed point (0 remaining extractions)
    /// or `--max-passes` is reached.
    #[arg(long)]
    fixpoint: bool,
    /// Maximum extraction passes when `--fixpoint` is active (must be >= 1).
    #[arg(
        long,
        value_name = "N",
        default_value_t = 16,
        requires = "fixpoint",
        value_parser = clap::value_parser!(u16).range(1..)
    )]
    max_passes: u16,
    /// Apply a serialized `Vec<FileEdit>` JSON file (e.g. `edits.json` from `--emit-extract-dag`)
    /// directly to a single repository directory with path-safety checks and rollback.
    #[arg(long, value_name = "EDITS_JSON")]
    apply_edits: Option<PathBuf>,
    /// Verify applied edits with `cargo check --all-targets`, rolling back failures.
    #[arg(long)]
    verify: bool,
    /// Verify applied Lean edits with the Lean 4 kernel (`lake build` / `lake env lean`),
    /// rolling back failures.
    #[arg(long, conflicts_with_all = ["verify", "verify_triple_kernel", "verify_vermilion", "verify_auto", "verify_cmd"])]
    verify_lake: bool,
    /// Verify Lean 4.35 proofs/certificates using the strict 3-kernel pipeline
    /// (`#print axioms` 3-axiom allowlist + `leanexport` + `nanoda_bin` strict 8 MiB stack +
    /// `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh --from-export --verbose`)
    /// in an isolated temporary `.olean` directory (leaving zero stray `.olean`s).
    #[arg(long, conflicts_with_all = ["verify", "verify_lake", "verify_vermilion", "verify_auto", "verify_cmd"])]
    verify_triple_kernel: bool,
    /// Verify applied Verus-annotated Rust edits with Vermilion (`vrml run`, Lean 4 kernel),
    /// rolling back failures.
    #[arg(long, conflicts_with_all = ["verify", "verify_lake", "verify_triple_kernel", "verify_auto", "verify_cmd"])]
    verify_vermilion: bool,
    /// Verify applied edits with zero-touch environment-aware verification (cached `flake.nix`
    /// dev-shell detection, Lean `lake` auto-detection when only `.lean` files are touched,
    /// `rust-toolchain.toml` rustup precedence, `CARGO_INCREMENTAL=0`, private
    /// `CARGO_TARGET_DIR`, linker fallback, and workspace package scoping).
    #[arg(long, conflicts_with_all = ["verify", "verify_lake", "verify_triple_kernel", "verify_vermilion", "verify_cmd"])]
    verify_auto: bool,
    /// Verify applied edits with a custom shell command instead of `cargo check`.
    #[arg(long, value_name = "CMD")]
    verify_cmd: Option<String>,
    /// Crate-relative module path for cross-file same-crate extractions.
    #[arg(long, value_name = "REL_PATH")]
    extract_to: Option<String>,
    /// Lift top-level Nickel `let` bindings duplicated across `.ncl` files into this
    /// repository-relative shared module (implies `--lang nickel` and dry-run unless
    /// `--apply`; plans Nickel only unless `--extract`/`--extract-to` is also given).
    #[arg(long, value_name = "REL_PATH")]
    extract_nickel: Option<String>,
    /// Lift duplicated top-level Lean `def`/`abbrev`/`theorem`/`lemma` declarations across
    /// `.lean` files into this repository-relative shared module (implies `--lang lean` and
    /// dry-run unless `--apply`; plans Lean only unless `--extract`/`--extract-to` is also
    /// given).
    #[arg(long, value_name = "REL_PATH")]
    extract_lean: Option<String>,
    /// Ingest one or more elaborated Lean 4 `Lean.Expr` JSON export files (generated by the
    /// `--emit-lean-dumper` metaprogram) into the similarity index alongside source files.
    #[arg(long, value_name = "JSON_PATH")]
    lean_elab_json: Vec<PathBuf>,
    /// Write the zero-dependency Lean 4 elaborated-`Expr` JSON dumper metaprogram to PATH
    /// and exit cleanly.
    #[arg(long, value_name = "PATH")]
    emit_lean_dumper: Option<PathBuf>,
    #[arg(long, value_name = "F")]
    min_jaccard: Option<f64>,
    #[arg(long, value_name = "F")]
    min_containment: Option<f64>,
    #[arg(long, value_name = "N")]
    max_matches: Option<usize>,
    /// Minimum normalized tokens for a function to be indexed.
    #[arg(long, value_name = "N")]
    min_tokens: Option<usize>,
    /// Include `tests/`, `benches/`, `examples/`, and `fixtures/` directories.
    #[arg(long)]
    include_tests: bool,
    /// Exclude paths matching a gitignore-style glob (repeatable).
    #[arg(long, value_name = "GLOB")]
    exclude: Vec<String>,
    /// Cap the number of worker threads.
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u16).range(1..))]
    jobs: Option<u16>,
    /// Write a Mneme workspace command JSON to PATH.
    #[arg(long, value_name = "PATH")]
    emit_mneme: Option<PathBuf>,
    /// Write a native Mneme external miner proposal (`mneme.miner-proposal.v1`) JSON to PATH.
    #[arg(long, value_name = "PATH")]
    emit_mneme_miner: Option<PathBuf>,
    /// Persist and load Mneme v2 lifecycle state (previous unit & relation IDs) at PATH
    /// so resolved seams emit `resolved` tombstones on subsequent scans.
    #[arg(long, value_name = "PATH")]
    mneme_prev_state: Option<PathBuf>,
    /// Load human-rejected Mneme seam/drift decisions JSON from PATH to suppress
    /// previously rejected seams and drift findings.
    #[arg(long, value_name = "PATH")]
    mneme_decisions: Option<PathBuf>,
    #[arg(long, value_name = "HEX", default_value = "")]
    base_rev: String,
    #[arg(
        long,
        value_name = "CLASS:LOCAL",
        default_value = "project:onix-engineering"
    )]
    scope: String,
    #[arg(long, value_name = "KEY", default_value = "vein-scan-1")]
    idempotency_key: String,
    /// Anti-unify literal-divergent clones into a parameterized helper.
    #[arg(long)]
    parameterize: bool,
    /// `--parameterize`, plus lift differing operators/method calls of same-file near
    /// clones into generic `F: Fn(..)` closure parameters.
    #[arg(long)]
    parameterize_closures: bool,
    /// Maximum literal (and closure) holes `--parameterize`/`--parameterize-closures` may
    /// lift into parameters.
    #[arg(
        long,
        value_name = "N",
        default_value_t = 4,
        requires = "parameterize_any",
        value_parser = clap::value_parser!(u16).range(1..)
    )]
    max_params: u16,
    /// Auto-delegate duplicate methods inside the same inherent `impl` block.
    #[arg(long)]
    extract_methods: bool,
    /// `--extract-methods`, plus extract same-module method clones on different structs
    /// into a shared field helper or a shared trait with default methods.
    #[arg(long)]
    extract_traits: bool,
    /// Inline private single-file duplicates at their call sites and delete them.
    #[arg(long)]
    inline_private: bool,
    /// Inline both single-file and cross-file private duplicates directly to the shared helper.
    #[arg(long)]
    inline_cross_file: bool,
    /// Auto-extract exact clones spanning two workspace crates into a shared crate.
    #[arg(long)]
    cross_crate: bool,
    /// Allow `--cross-crate` to scaffold a new workspace shared library crate (implies `--cross-crate`).
    #[arg(long)]
    create_shared_crate: bool,
    /// Rewrite first-party duplicates of exported functions in already-direct dependencies
    /// to delegate to `::<crate>::...` when `--extract`/`--apply` is active.
    #[arg(long)]
    delegate_deps: bool,
    /// Resolve and scan repository dependencies: none, direct, transitive, or owned.
    #[arg(
        long,
        value_name = "MODE",
        default_value = "none",
        value_parser = parse_deps_mode
    )]
    deps: DepsMode,
    /// Control dependency match filtering: first-party-vs-deps or all.
    #[arg(
        long,
        value_name = "SCOPE",
        default_value = "first-party-vs-deps",
        value_parser = parse_dep_match_scope
    )]
    dep_scope: DepMatchScope,
    /// Include private items from dependency crates (by default only public dep items are indexed).
    #[arg(long)]
    include_private_deps: bool,
    /// Promote git or local-path dependencies owned by ORG to first-party (repeatable).
    #[arg(long, value_name = "ORG")]
    owned_org: Vec<String>,
    /// Pass `--offline` to Cargo and Nix dependency resolvers.
    #[arg(long)]
    offline: bool,
    /// Group cross-unit seams and co-referenced types into shared-library bundle plans.
    #[arg(long)]
    plan_shared_libs: bool,
    /// Detect clones of inner AST blocks (loops, matches, ifs) inside functions.
    #[arg(long)]
    blocks: bool,
    /// Auto-extract identical inner blocks of same-file functions into a private helper
    /// (implies `--blocks`).
    #[arg(long)]
    extract_blocks: bool,
    /// Type unsuffixed numeric literals from local context so `--parameterize` can lift
    /// them (method calls are still restricted to inherent/prelude-safe methods).
    #[arg(long)]
    semantic: bool,
    /// Comma-separated source languages to scan: rust, nix, nickel, python, ts, lean, nssa/noble, c, go, or all
    /// (default: rust, or lean when `--extract-lean`/`--lean-elab-json` is passed alone).
    #[arg(
        long,
        value_name = "LIST",
        value_delimiter = ',',
        value_parser = parse_language_choice
    )]
    lang: Vec<LanguageChoice>,
    /// Print diverging-hunk diagnostics for near clones.
    #[arg(long)]
    explain_diffs: bool,
    /// Allow `--extract` / `--fixpoint` plans that do not strictly shrink non-whitespace bytes.
    #[arg(long)]
    allow_additive: bool,
    /// Disable the incremental extraction cache.
    #[arg(long)]
    no_cache: bool,
    /// Print extraction cache hit/miss statistics to stderr.
    #[arg(long)]
    cache_stats: bool,
    /// Delete the extraction cache file before scanning.
    #[arg(long)]
    clear_cache: bool,
    /// Content-addressed object store directory (`<DIR>/blobs/<blake3>.blob`, compatible
    /// with Noble's `DiskBlobStore`; falls back to `$VEIN_CA_STORE` when unset).
    #[arg(long, value_name = "DIR")]
    ca_store: Option<PathBuf>,
    /// Load repository configuration from a `.vein.toml` file.
    #[arg(long, value_name = "PATH")]
    config: Option<PathBuf>,
    /// Write a ratchet baseline snapshot JSON to PATH.
    #[arg(long, value_name = "PATH")]
    save_baseline: Option<PathBuf>,
    /// Compare scan results against a baseline snapshot JSON and exit non-zero on regression.
    #[arg(long, value_name = "PATH")]
    baseline: Option<PathBuf>,
    /// Print a concise Subtractive Hardening scorecard (totals, headroom, and next target).
    #[arg(long)]
    scorecard: bool,
    /// Print only the single highest-leverage duplication cluster for the next subtractive pass.
    #[arg(long)]
    next_target: bool,
    /// Emit a deterministic JSON manifest (`vein-store-promotions/v1`) of disjoint-span
    /// promotion candidates ranked by removable non-whitespace bytes and ROI to stdout.
    #[arg(long)]
    emit_store_promotions: bool,
    /// Emit ready-to-claim `.cairn/changes/` proposals under DIR.
    #[arg(long, value_name = "DIR")]
    emit_cairn: Option<PathBuf>,
    /// Maximum Cairn proposals written by `--emit-cairn`.
    #[arg(
        long,
        value_name = "N",
        default_value_t = 5,
        value_parser = clap::value_parser!(u16).range(1..)
    )]
    max_cairn_proposals: u16,
    /// Synthesize compilable shared library crates, per-consumer patches, and a typed
    /// Lattice Nickel workflow (`extract-plan.ncl`) under DIR.
    #[arg(long, value_name = "DIR")]
    emit_extract_dag: Option<PathBuf>,
    /// Maximum shared-library bundles emitted by `--emit-extract-dag`.
    #[arg(
        long,
        value_name = "N",
        default_value_t = 5,
        value_parser = clap::value_parser!(u16).range(1..)
    )]
    max_extract_bundles: u16,
    /// Build a pre-indexed fleet leaf-crate index JSON file at PATH from the given leaf repositories.
    #[arg(long, value_name = "PATH", conflicts_with = "fleet_index")]
    build_fleet_index: Option<PathBuf>,
    /// Enrich a built fleet leaf-crate index with `compiler-lab --emit-mir-manifest` JSON
    /// (`mir_hash` and `mir_summary` on matching entries; repeatable).
    #[arg(long, value_name = "PATH", requires = "build_fleet_index")]
    mir_manifest: Vec<PathBuf>,
    /// Check scanned repositories against a pre-built fleet leaf-crate index JSON file.
    #[arg(long, value_name = "PATH", conflicts_with = "build_fleet_index")]
    fleet_index: Option<PathBuf>,
    /// Exit non-zero when `--fleet-index` reports any duplicate of an indexed leaf-crate helper.
    #[arg(long, requires = "fleet_index")]
    fail_on_fleet_seams: bool,
    /// Synthesize a cross-repo shared Nickel contract module, per-repo edits, and manifest under DIR.
    #[arg(long, value_name = "DIR")]
    emit_nickel_contracts: Option<PathBuf>,
    /// Detect cross-language schema & contract drift across Rust, Nickel, TypeScript, and Lean.
    #[arg(long)]
    check_schema_drift: bool,
    /// Exit non-zero when `--check-schema-drift` detects any drifted schema group.
    #[arg(long, requires = "check_schema_drift")]
    fail_on_schema_drift: bool,
    /// Audit architectural coupling: fat dependency edges, FCIS pure-core carving, and vendor drift.
    #[arg(long)]
    audit_arch: bool,
    /// Find algorithmically equivalent Rust functions via bounded e-graph saturation.
    #[arg(long)]
    find_algo_equiv: bool,
    /// Write synthesized Lean 4 equivalence proofs (and Verus harnesses when available) to DIR
    /// during `--find-algo-equiv` (combinable with `--verify-lake`).
    #[arg(long, value_name = "DIR", requires = "find_algo_equiv")]
    emit_lean_proofs: Option<PathBuf>,
    /// Find non-equivalent near-clone pure functions across crates and probe them with Lean 4
    /// (`bv_decide`) to classify `strictly-weaker`/`strictly-stronger` semantic drift with
    /// concrete counterexamples.
    #[arg(long)]
    find_semantic_drift: bool,
    /// Find Nickel-vs-Nickel contract semantic drift across `.ncl` files by comparing anchored
    /// regex string languages with concrete counterexample witnesses.
    #[arg(long)]
    find_nickel_drift: bool,
    /// Exit non-zero when `--find-semantic-drift` or `--find-nickel-drift` reports any
    /// high-confidence `strictly-weaker` drift finding (CI regression gate).
    #[arg(long, requires = "weaker_drift_mode")]
    fail_on_weaker_drift: bool,
    /// Include cross-domain pairs with no shared identifier stem in `--find-semantic-drift`
    /// high-confidence classification and `--fail-on-weaker-drift` gating.
    #[arg(long, requires = "find_semantic_drift")]
    drift_include_cross_domain: bool,
    /// Synthesize and Lean-4-verify in-place repairs for high-confidence `strictly-weaker`
    /// Rust validators during `--find-semantic-drift` (dry-run unified diff by default;
    /// combine with `--apply` to write verified edits).
    #[arg(long, requires = "find_semantic_drift")]
    fix_semantic_drift: bool,
    /// Unified one-shot proof-carrying drift fixpoint: repairs high-confidence `strictly-weaker`
    /// Rust validators first (verified in Lean 4), then tightens unblocked weaker Nickel
    /// contracts (verified in Lean 4), and optionally emits/audits `RustNickelEquivCerts.lean`
    /// (dry-run by default; combine with `--apply` to write verified edits).
    #[arg(long)]
    fix_all_drift: bool,
    /// Restrict scan, `--find-semantic-drift`, `--find-algo-equiv`, `--consolidate-algo-equiv`,
    /// `--check-rust-nickel-drift`, or `--fix-all-drift` findings to items touched relative
    /// to git revision `REV` (plus working-tree edits) for sub-second PR gating.
    #[arg(long, value_name = "REV")]
    diff_base: Option<String>,
    /// Cross-language Rust ↔ Nickel contract semantic equivalence and drift check via Lean 4.
    #[arg(long)]
    check_rust_nickel_drift: bool,
    /// Exit non-zero when `--check-rust-nickel-drift` detects any Rust ↔ Nickel policy drift.
    #[arg(long, requires = "check_rust_nickel_drift")]
    fail_on_rust_nickel_drift: bool,
    /// Exit non-zero when `--check-rust-nickel-drift` detects any high-confidence
    /// `nickel-strictly-weaker` drift finding (CI regression gate).
    #[arg(long, requires = "check_rust_nickel_drift")]
    fail_on_weaker_rust_nickel_drift: bool,
    /// Synthesize and Lean-4-verify tightening edits for weaker Nickel contracts
    /// (dry-run unified diff by default; combine with `--apply` to write verified edits).
    #[arg(long, requires = "check_rust_nickel_drift")]
    fix_rust_nickel_drift: bool,
    /// Write a self-contained Lean 4 equivalence certificate bundle (`RustNickelEquivCerts.lean`)
    /// for all `ProvenEquivalent` Rust ↔ Nickel pairs to PATH during `--check-rust-nickel-drift`
    /// or `--fix-all-drift`.
    #[arg(long, value_name = "PATH", requires = "rn_cert_mode")]
    emit_lean_certs: Option<PathBuf>,
    /// Write synthesized `#[kani::proof]` differential equivalence harnesses and a
    /// `compiler-lab` manifest to DIR during `--find-algo-equiv`.
    #[arg(long, value_name = "DIR", requires = "find_algo_equiv")]
    emit_kani_harnesses: Option<PathBuf>,
    /// Ingest one or more Charon LLBC / rustc MIR JSON summary files during `--find-algo-equiv`.
    #[arg(long, value_name = "JSON_PATH", requires = "find_algo_equiv")]
    mir_json: Vec<PathBuf>,
    /// Extract whole-crate MIR via `compiler-lab validate vein-equiv --emit-mir-manifest`
    /// for Cargo manifests under the scanned repo roots during `--find-algo-equiv`.
    #[arg(long)]
    use_compiler_lab_mir: bool,
    /// Proof-carrying algorithmic consolidation: verify cross-crate pure equivalence classes
    /// in Lean 4, scaffold a `#![no_std]` zero-dependency shared crate, delegate every verified
    /// duplicate, and prune dead `const`/`use` items (dry-run by default; `--apply` writes).
    #[arg(long)]
    consolidate_algo_equiv: bool,
    /// Format synthesized shared-crate files with `rustfmt` during `--consolidate-algo-equiv --apply`.
    #[arg(long, requires = "consolidate_algo_equiv")]
    auto_rustfmt: bool,
    /// Independently audit emitted Lean 4 equivalence certificates (`EquivCerts.lean` or
    /// `--emit-lean-certs`) theorems & axioms using `compiler-lab validate vein-equiv`.
    #[arg(long, requires = "cert_producer")]
    verify_compiler_lab: bool,
    /// Emit a canonical Kamacite Preserves/Valence proof-certificate receipt at PATH via `kamacite-validate validate-vein-proof-cert`.
    #[arg(long, value_name = "PATH", requires = "cert_producer")]
    emit_kamacite_receipt: Option<PathBuf>,
    /// Evaluate walked `.ncl` files via Kamacite's sandboxed `export-nickel-contracts` and merge
    /// resolved regex/predicate contracts into `--check-rust-nickel-drift` or `--fix-all-drift`.
    #[arg(long)]
    use_kamacite_nickel: bool,
    /// Name of the `#![no_std]` shared crate synthesized by `--consolidate-algo-equiv`
    /// (default `vein-shared-core`).
    #[arg(
        long,
        value_name = "NAME",
        requires = "consolidate_algo_equiv",
        conflicts_with = "into_crate"
    )]
    shared_crate_name: Option<String>,
    /// Incrementally consolidate into an existing workspace shared crate `crates/<NAME>`,
    /// reusing existing `pub fn` items as canonical roots and appending newly verified ones.
    #[arg(
        long,
        value_name = "NAME",
        requires = "consolidate_algo_equiv",
        conflicts_with = "shared_crate_name"
    )]
    into_crate: Option<String>,
    /// Disable automatic hierarchical factoring of specialized canonical helpers inside the
    /// shared crate synthesized by `--consolidate-algo-equiv`.
    #[arg(long, requires = "consolidate_algo_equiv")]
    no_factor_shared: bool,
    /// Disable automatic synthesis of parameterized base helpers (e.g. `40` vs `64` -> `len: usize`)
    /// during `--consolidate-algo-equiv`.
    #[arg(long, requires = "consolidate_algo_equiv")]
    no_synth_param_bases: bool,
    /// Skip emitting `crates/<shared>/proofs/EquivCerts.lean` during `--consolidate-algo-equiv`.
    #[arg(long, requires = "consolidate_algo_equiv")]
    no_proof_cert: bool,
    /// Skip emitting `#[cfg(test)] mod witness_tests` regression tests in the shared crate
    /// during `--consolidate-algo-equiv`.
    #[arg(long, requires = "consolidate_algo_equiv")]
    no_witness_tests: bool,
    /// External owned leaf repository directory to match and delegate against during
    /// `--consolidate-algo-equiv` with Lean 4 equivalence proofs (repeatable).
    #[arg(
        long,
        value_name = "LEAF_REPO_DIR",
        requires = "consolidate_algo_equiv"
    )]
    fleet_leaf_repo: Vec<PathBuf>,
    /// Opt-in with `--consolidate-algo-equiv`: also fix and consolidate Lean-proven
    /// `strictly-weaker` drift sites that share a function name with the canonical class.
    #[arg(long, requires = "consolidate_algo_equiv")]
    adopt_drift: bool,
    /// Query `kiln-fleet claims` and automatically exclude paths claimed by peer sessions on
    /// the scanned repositories (refuses to proceed if a peer holds whole-repo `.`).
    #[arg(long)]
    respect_kiln_claims: bool,
    /// Own Kiln session ID to ignore when `--respect-kiln-claims` filters active claims
    /// (defaults to `$KILN_SESSION` when unset).
    #[arg(long, value_name = "SESSION", requires = "respect_kiln_claims")]
    kiln_session: Option<String>,
    /// Repository directories to scan (or single target repo for `--apply-edits`, defaulting to `.`).
    #[arg(
        value_name = "REPO_DIR",
        required_unless_present_any = ["apply_edits", "emit_lean_dumper", "lean_elab_json"]
    )]
    repos: Vec<PathBuf>,
}

/// Fully resolved CLI configuration.
#[derive(Debug)]
pub struct CliArgs {
    pub repos: Vec<PathBuf>,
    pub format: OutputFormat,
    pub cross_repo: Option<CrossRepoPolicy>,
    pub extract_mode: ExtractMode,
    /// Whether `--extract` / `--fix` was explicitly passed on the command line.
    pub extract_requested: bool,
    /// Iterative fixed-point extraction mode (`--fixpoint`, `--max-passes`).
    pub fixpoint: FixpointMode,
    /// Serialized `Vec<FileEdit>` JSON file to apply directly (`--apply-edits`).
    pub apply_edits: Option<PathBuf>,
    pub verify_mode: VerifyMode,
    pub extract_to: Option<String>,
    /// Repository-relative shared Nickel module for `--extract-nickel`.
    pub extract_nickel: Option<String>,
    /// Repository-relative shared Lean module for `--extract-lean`.
    pub extract_lean: Option<String>,
    /// Elaborated Lean 4 `Lean.Expr` JSON files to ingest (`--lean-elab-json`).
    pub lean_elab_json: Vec<PathBuf>,
    /// Output path for writing the Lean 4 elaborated-`Expr` dumper script (`--emit-lean-dumper`).
    pub emit_lean_dumper: Option<PathBuf>,
    pub rust_extraction: RustExtraction,
    pub min_jaccard: f64,
    pub min_containment: f64,
    pub max_matches: usize,
    pub explicit_min_jaccard: Option<f64>,
    pub explicit_min_containment: Option<f64>,
    pub explicit_max_matches: Option<usize>,
    pub min_tokens: Option<usize>,
    pub include_tests: bool,
    pub excludes: Vec<String>,
    pub jobs: Option<usize>,
    pub emit_mneme: Option<PathBuf>,
    pub emit_mneme_miner: Option<PathBuf>,
    pub mneme_prev_state: Option<PathBuf>,
    pub mneme_decisions: Option<PathBuf>,
    pub base_rev: String,
    pub scope: String,
    pub idempotency_key: String,
    pub features: FeatureRequests,
    pub cache: CacheOptions,
    /// Explicit `--ca-store <DIR>` directory (runtime also falls back to `$VEIN_CA_STORE`).
    pub ca_store: Option<PathBuf>,
    pub config: Option<PathBuf>,
    pub save_baseline: Option<PathBuf>,
    pub baseline: Option<PathBuf>,
    pub scorecard: bool,
    pub next_target: bool,
    pub emit_store_promotions: bool,
    pub emit_cairn: Option<PathBuf>,
    pub max_cairn_proposals: usize,
    /// Output directory for synthesized shared-lib crates, patches, and `extract-plan.ncl`.
    pub emit_extract_dag: Option<PathBuf>,
    /// Maximum shared-library bundles emitted by `--emit-extract-dag`.
    pub max_extract_bundles: usize,
    /// Source languages scanned (`--lang`; default Rust only).
    pub languages: BTreeSet<SourceLanguage>,
    /// Which dependencies to resolve and index (`--deps`).
    pub deps: DepsMode,
    /// Dependency match scope (`--dep-scope`).
    pub dep_scope: DepMatchScope,
    /// Whether non-public items from dependency crates are included (`--include-private-deps`).
    pub include_private_deps: bool,
    /// Organization/owner names promoted from dependency to first-party (`--owned-org`).
    pub owned_orgs: Vec<String>,
    /// Offline mode for dependency resolvers (`--offline`).
    pub offline: bool,
    /// Plan coherent shared-library bundles from the unit graph (`--plan-shared-libs`).
    pub plan_shared_libs: bool,
    /// Output path for building a pre-indexed fleet leaf-crate index (`--build-fleet-index`).
    pub build_fleet_index: Option<PathBuf>,
    /// Repeatable `compiler-lab --emit-mir-manifest` JSON paths to enrich `--build-fleet-index`.
    pub mir_manifests: Vec<PathBuf>,
    /// Pre-built fleet leaf-crate index JSON to check scanned repos against (`--fleet-index`).
    pub fleet_index: Option<PathBuf>,
    /// Exit non-zero when `--fleet-index` finds duplicates (`--fail-on-fleet-seams`).
    pub fail_on_fleet_seams: bool,
    /// Output directory for cross-repo Nickel contract library extraction (`--emit-nickel-contracts`).
    pub emit_nickel_contracts: Option<PathBuf>,
    /// Run cross-language Rust/Nickel/TS schema drift detection (`--check-schema-drift`).
    pub check_schema_drift: bool,
    /// Exit non-zero when `--check-schema-drift` reports drifted groups (`--fail-on-schema-drift`).
    pub fail_on_schema_drift: bool,
    /// Run architectural audit (`--audit-arch`: fat dep edges, pure-core carving, vendor drift).
    pub audit_arch: bool,
    /// Run bounded e-graph algorithmic equivalence detection (`--find-algo-equiv`).
    pub find_algo_equiv: bool,
    /// Output directory for synthesized Lean 4 equivalence proofs (`--emit-lean-proofs`).
    pub emit_lean_proofs: Option<PathBuf>,
    /// Run Lean 4 semantic-drift counterexample finder (`--find-semantic-drift`).
    pub find_semantic_drift: bool,
    /// Run Nickel-vs-Nickel anchored-regex contract drift finder (`--find-nickel-drift`).
    pub find_nickel_drift: bool,
    /// Exit non-zero when `--find-semantic-drift` or `--find-nickel-drift` reports high-confidence
    /// `strictly-weaker` findings (`--fail-on-weaker-drift`).
    pub fail_on_weaker_drift: bool,
    /// Include cross-domain pairs in high-confidence drift gating (`--drift-include-cross-domain`).
    pub drift_include_cross_domain: bool,
    /// Synthesize and Lean-4-verify in-place Rust drift repairs (`--fix-semantic-drift`).
    pub fix_semantic_drift: bool,
    /// Run unified one-shot Rust + Rust ↔ Nickel proof-carrying drift fixpoint (`--fix-all-drift`).
    pub fix_all_drift: bool,
    /// Git base revision for PR-scoped diff filtering (`--diff-base`).
    pub diff_base: Option<String>,
    /// Run cross-language Rust ↔ Nickel Lean 4 equivalence & drift check (`--check-rust-nickel-drift`).
    pub check_rust_nickel_drift: bool,
    /// Exit non-zero on Rust ↔ Nickel policy drift (`--fail-on-rust-nickel-drift`).
    pub fail_on_rust_nickel_drift: bool,
    /// Exit non-zero on high-confidence `nickel-strictly-weaker` drift (`--fail-on-weaker-rust-nickel-drift`).
    pub fail_on_weaker_rust_nickel_drift: bool,
    /// Synthesize and Lean-4-verify Nickel contract tightening edits (`--fix-rust-nickel-drift`).
    pub fix_rust_nickel_drift: bool,
    /// Output path for Rust ↔ Nickel Lean 4 equivalence certificate bundle (`--emit-lean-certs`).
    pub emit_lean_certs: Option<PathBuf>,
    /// Output directory for `#[kani::proof]` differential harnesses (`--emit-kani-harnesses`).
    pub emit_kani_harnesses: Option<PathBuf>,
    /// Charon LLBC / rustc MIR JSON files to ingest (`--mir-json`).
    pub mir_json: Vec<PathBuf>,
    /// Extract whole-crate MIR via `compiler-lab validate vein-equiv --emit-mir-manifest` (`--use-compiler-lab-mir`).
    pub use_compiler_lab_mir: bool,
    /// Run proof-carrying algorithmic consolidation (`--consolidate-algo-equiv`).
    pub consolidate_algo_equiv: bool,
    /// Auto-format synthesized shared crate with `rustfmt` (`--auto-rustfmt`).
    pub auto_rustfmt: bool,
    /// Independently audit `EquivCerts.lean` via `compiler-lab validate vein-equiv` (`--verify-compiler-lab`).
    pub verify_compiler_lab: bool,
    /// Independently verify Lean 4.35 proofs/certificates via strict 3-kernel replay
    /// (`#print axioms` + `leanexport` + `nanoda_bin` 8 MiB + `con-ron --verified --jobs=1`
    /// + `leanchecker-paranoid --fresh`) (`--verify-triple-kernel`).
    pub verify_triple_kernel: bool,
    /// Emit Kamacite Preserves/Valence proof-cert receipt at PATH (`--emit-kamacite-receipt`).
    pub emit_kamacite_receipt: Option<PathBuf>,
    /// Evaluate walked `.ncl` files via Kamacite's sandboxed `export-nickel-contracts` (`--use-kamacite-nickel`).
    pub use_kamacite_nickel: bool,
    /// Shared crate name for `--consolidate-algo-equiv` (`--shared-crate-name` or `--into-crate`).
    pub shared_crate_name: Option<String>,
    /// Incrementally consolidate into an already-existing shared crate (`--into-crate`).
    pub into_existing_crate: bool,
    /// Hierarchically factor specialized helpers inside the shared crate (default `true`;
    /// disabled by `--no-factor-shared`).
    pub factor_shared_crate: bool,
    /// Auto-synthesize parameterized base helpers from literal-divergent classes (default `true`;
    /// disabled by `--no-synth-param-bases`).
    pub synthesize_param_bases: bool,
    /// Emit `crates/<shared>/proofs/EquivCerts.lean` (default `true`; disabled by `--no-proof-cert`).
    pub emit_proof_cert: bool,
    /// Emit `#[cfg(test)] mod witness_tests` in the shared crate (default `true`; disabled by `--no-witness-tests`).
    pub emit_witness_tests: bool,
    /// External owned leaf repository directories for cross-repo consolidation (`--fleet-leaf-repo`).
    pub fleet_leaf_repos: Vec<PathBuf>,
    /// Adopt Lean-proven `strictly-weaker` same-named drift sites (`--adopt-drift`).
    pub adopt_drift: bool,
    /// Auto-exclude peer-claimed Kiln scopes on scanned repos (`--respect-kiln-claims`).
    pub respect_kiln_claims: bool,
    /// Own Kiln session ID ignored by `--respect-kiln-claims` (`--kiln-session`).
    pub kiln_session: Option<String>,
}

impl CliArgs {
    pub fn resolved_cross_repo_policy(&self) -> CrossRepoPolicy {
        let default_policy = if self.repos.len() <= 1 {
            CrossRepoPolicy::IncludeSameRepo
        } else {
            CrossRepoPolicy::CrossRepoOnly
        };
        self.cross_repo.unwrap_or(default_policy)
    }

    /// Whether dependency scanning should filter to public items only.
    pub fn dep_public_only(&self) -> bool {
        self.deps != DepsMode::None && !self.include_private_deps
    }

    /// Resolve the single top-level execution mode, failing closed when two or more
    /// mutually exclusive specialized modes are specified simultaneously.
    pub fn resolve_mode(&self) -> Result<CliMode, String> {
        let mut active = Vec::new();
        if self.emit_lean_dumper.is_some() {
            active.push(CliMode::EmitLeanDumper);
        }
        if self.apply_edits.is_some() {
            active.push(CliMode::ApplyEdits);
        }
        if self.build_fleet_index.is_some() {
            active.push(CliMode::BuildFleetIndex);
        }
        if self.fleet_index.is_some() {
            active.push(CliMode::FleetIndex);
        }
        if self.emit_nickel_contracts.is_some() {
            active.push(CliMode::EmitNickelContracts);
        }
        if self.check_schema_drift {
            active.push(CliMode::CheckSchemaDrift);
        }
        if self.audit_arch {
            active.push(CliMode::AuditArch);
        }
        if self.fix_all_drift {
            active.push(CliMode::FixAllDrift);
        }
        if self.check_rust_nickel_drift {
            active.push(CliMode::CheckRustNickelDrift);
        }
        if self.find_algo_equiv {
            active.push(CliMode::FindAlgoEquiv);
        }
        if self.find_semantic_drift {
            active.push(CliMode::FindSemanticDrift);
        }
        if self.find_nickel_drift {
            active.push(CliMode::FindNickelDrift);
        }
        if self.consolidate_algo_equiv {
            active.push(CliMode::ConsolidateAlgoEquiv);
        }
        // `--verify-triple-kernel` acts as a standalone verification mode when no other
        // specialized mode or extraction/apply workflow is active.
        if self.verify_triple_kernel && active.is_empty() && self.extract_mode == ExtractMode::Off {
            active.push(CliMode::VerifyTripleKernel);
        }

        match active.as_slice() {
            [] => Ok(CliMode::Scan),
            [only] => Ok(*only),
            many => {
                let names: Vec<&'static str> = many.iter().map(|m| m.flag_name()).collect();
                Err(format!(
                    "mutually exclusive execution modes cannot be combined: {}",
                    names.join(", ")
                ))
            }
        }
    }
}

/// Exhaustively validate that the resolved [`CliMode`] and all mode-sensitive action,
/// filter, ratchet, and output flags are mutually compatible.
pub fn validate_mode_flags(cli: &CliArgs) -> Result<(), String> {
    let mode = cli.resolve_mode()?;

    if mode != CliMode::Scan {
        if cli.extract_requested {
            return Err(format!(
                "--extract cannot be combined with {}",
                mode.flag_name()
            ));
        }
        if cli.extract_to.is_some() {
            return Err(format!(
                "--extract-to cannot be combined with {}",
                mode.flag_name()
            ));
        }
        if cli.extract_nickel.is_some() {
            return Err(format!(
                "--extract-nickel cannot be combined with {}",
                mode.flag_name()
            ));
        }
        if cli.extract_lean.is_some() {
            return Err(format!(
                "--extract-lean cannot be combined with {}",
                mode.flag_name()
            ));
        }
    }

    if let FixpointMode::Enabled { max_passes } = cli.fixpoint {
        if max_passes == 0 {
            return Err("--max-passes must be >= 1".to_owned());
        }
        if mode != CliMode::Scan {
            return Err(format!(
                "--fixpoint cannot be combined with {}",
                mode.flag_name()
            ));
        }
        if cli.extract_mode != ExtractMode::Apply {
            return Err(
                "--fixpoint requires --apply (dry-run does not mutate files across passes)"
                    .to_owned(),
            );
        }
    }

    if cli.diff_base.is_some() {
        match mode {
            CliMode::Scan
            | CliMode::FindSemanticDrift
            | CliMode::FindAlgoEquiv
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::CheckRustNickelDrift
            | CliMode::FixAllDrift => {}
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FindNickelDrift
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--diff-base is not supported with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.extract_mode == ExtractMode::Apply {
        match mode {
            CliMode::Scan | CliMode::FixAllDrift | CliMode::ConsolidateAlgoEquiv => {}
            CliMode::FindSemanticDrift => {
                if !cli.fix_semantic_drift {
                    return Err(
                        "--apply with --find-semantic-drift requires --fix-semantic-drift"
                            .to_owned(),
                    );
                }
            }
            CliMode::CheckRustNickelDrift => {
                if !cli.fix_rust_nickel_drift {
                    return Err(
                        "--apply with --check-rust-nickel-drift requires --fix-rust-nickel-drift"
                            .to_owned(),
                    );
                }
            }
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FindAlgoEquiv
            | CliMode::FindNickelDrift
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--apply is not supported with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.baseline.is_some() {
        match mode {
            CliMode::Scan => {}
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FixAllDrift
            | CliMode::CheckRustNickelDrift
            | CliMode::FindAlgoEquiv
            | CliMode::FindSemanticDrift
            | CliMode::FindNickelDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--baseline is only supported in default scan mode, not with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.save_baseline.is_some() {
        match mode {
            CliMode::Scan => {}
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FixAllDrift
            | CliMode::CheckRustNickelDrift
            | CliMode::FindAlgoEquiv
            | CliMode::FindSemanticDrift
            | CliMode::FindNickelDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--save-baseline is only supported in default scan mode, not with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.scorecard || cli.next_target || cli.emit_store_promotions {
        let flag = if cli.emit_store_promotions {
            "--emit-store-promotions"
        } else if cli.next_target {
            "--next-target"
        } else {
            "--scorecard"
        };
        match mode {
            CliMode::Scan => {}
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FixAllDrift
            | CliMode::CheckRustNickelDrift
            | CliMode::FindAlgoEquiv
            | CliMode::FindSemanticDrift
            | CliMode::FindNickelDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "{flag} is only supported in default scan mode, not with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.format == OutputFormat::Sarif {
        match mode {
            CliMode::Scan => {
                if cli.extract_mode != ExtractMode::Off {
                    return Err("--sarif cannot be combined with --extract/--apply".to_owned());
                }
            }
            CliMode::CheckRustNickelDrift | CliMode::FindAlgoEquiv | CliMode::FindSemanticDrift => {
            }
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FixAllDrift
            | CliMode::FindNickelDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--sarif cannot be combined with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.use_compiler_lab_mir {
        match mode {
            CliMode::FindAlgoEquiv => {}
            CliMode::Scan
            | CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FixAllDrift
            | CliMode::CheckRustNickelDrift
            | CliMode::FindSemanticDrift
            | CliMode::FindNickelDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--use-compiler-lab-mir is only supported with --find-algo-equiv, not {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.use_kamacite_nickel {
        match mode {
            CliMode::CheckRustNickelDrift | CliMode::FixAllDrift => {}
            CliMode::Scan
            | CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FindAlgoEquiv
            | CliMode::FindSemanticDrift
            | CliMode::FindNickelDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--use-kamacite-nickel is only supported with --check-rust-nickel-drift or --fix-all-drift, not {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.mneme_prev_state.is_some() {
        match mode {
            CliMode::Scan => {}
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FixAllDrift
            | CliMode::CheckRustNickelDrift
            | CliMode::FindAlgoEquiv
            | CliMode::FindSemanticDrift
            | CliMode::FindNickelDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--mneme-prev-state is only supported in default scan mode, not with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.mneme_decisions.is_some() {
        match mode {
            CliMode::Scan
            | CliMode::FindSemanticDrift
            | CliMode::CheckRustNickelDrift
            | CliMode::FixAllDrift => {}
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::BuildFleetIndex
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FindAlgoEquiv
            | CliMode::FindNickelDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--mneme-decisions is not supported with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.emit_mneme.is_some() {
        match mode {
            CliMode::Scan
            | CliMode::FindAlgoEquiv
            | CliMode::FindSemanticDrift
            | CliMode::CheckRustNickelDrift
            | CliMode::FixAllDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::BuildFleetIndex => {}
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FindNickelDrift
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--emit-mneme is not supported with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    if cli.emit_mneme_miner.is_some() {
        match mode {
            CliMode::Scan
            | CliMode::FindAlgoEquiv
            | CliMode::FindSemanticDrift
            | CliMode::CheckRustNickelDrift
            | CliMode::FixAllDrift
            | CliMode::ConsolidateAlgoEquiv
            | CliMode::BuildFleetIndex => {}
            CliMode::EmitLeanDumper
            | CliMode::ApplyEdits
            | CliMode::FleetIndex
            | CliMode::EmitNickelContracts
            | CliMode::CheckSchemaDrift
            | CliMode::AuditArch
            | CliMode::FindNickelDrift
            | CliMode::VerifyTripleKernel => {
                return Err(format!(
                    "--emit-mneme-miner is not supported with {}",
                    mode.flag_name()
                ));
            }
        }
    }

    Ok(())
}

impl From<RawArgs> for CliArgs {
    fn from(raw: RawArgs) -> Self {
        let cross_repo = if raw.include_same_repo {
            Some(CrossRepoPolicy::IncludeSameRepo)
        } else if raw.cross_repo_only {
            Some(CrossRepoPolicy::CrossRepoOnly)
        } else {
            None
        };
        let extract_mode = if raw.apply {
            ExtractMode::Apply
        } else if raw.extract
            || raw.extract_to.is_some()
            || raw.extract_nickel.is_some()
            || raw.extract_lean.is_some()
        {
            ExtractMode::DryRun
        } else {
            ExtractMode::Off
        };
        let rust_extraction = if raw.extract
            || raw.extract_to.is_some()
            || (raw.extract_nickel.is_none() && raw.extract_lean.is_none())
        {
            RustExtraction::Planned
        } else {
            RustExtraction::Skipped
        };
        let lean_only_default = raw.lang.is_empty()
            && (raw.extract_lean.is_some() || !raw.lean_elab_json.is_empty())
            && !raw.extract
            && raw.extract_to.is_none()
            && raw.extract_nickel.is_none();
        let mut languages = if lean_only_default {
            BTreeSet::from([SourceLanguage::Lean])
        } else {
            resolve_languages(&raw.lang)
        };
        if raw.extract_nickel.is_some() || raw.find_nickel_drift {
            languages.insert(SourceLanguage::Nickel);
        }
        if raw.extract_lean.is_some() || !raw.lean_elab_json.is_empty() {
            languages.insert(SourceLanguage::Lean);
        }
        let verify_mode = match raw.verify_cmd {
            Some(cmd) => VerifyMode::CustomCommand(cmd),
            None if raw.verify_vermilion => VerifyMode::VermilionCheck,
            None if raw.verify_triple_kernel => VerifyMode::TripleKernel,
            None if raw.verify_lake => VerifyMode::LakeCheck,
            None if raw.verify_auto => VerifyMode::Auto,
            None if raw.verify => VerifyMode::CargoCheck,
            None => VerifyMode::Off,
        };
        let fixpoint = if raw.fixpoint {
            FixpointMode::Enabled {
                max_passes: usize::from(raw.max_passes),
            }
        } else {
            FixpointMode::Off
        };
        let repos = if raw.apply_edits.is_some() && raw.repos.is_empty() {
            vec![PathBuf::from(".")]
        } else {
            raw.repos
        };
        Self {
            repos,
            format: if raw.sarif {
                OutputFormat::Sarif
            } else if raw.json {
                OutputFormat::Json
            } else {
                OutputFormat::Human
            },
            cross_repo,
            extract_mode,
            extract_requested: raw.extract,
            fixpoint,
            apply_edits: raw.apply_edits,
            verify_mode,
            extract_to: raw.extract_to,
            extract_nickel: raw.extract_nickel,
            extract_lean: raw.extract_lean,
            lean_elab_json: raw.lean_elab_json,
            emit_lean_dumper: raw.emit_lean_dumper,
            rust_extraction,
            min_jaccard: raw.min_jaccard.unwrap_or(0.30),
            min_containment: raw.min_containment.unwrap_or(0.55),
            max_matches: raw.max_matches.unwrap_or(40),
            explicit_min_jaccard: raw.min_jaccard,
            explicit_min_containment: raw.min_containment,
            explicit_max_matches: raw.max_matches,
            min_tokens: raw.min_tokens,
            include_tests: raw.include_tests,
            excludes: raw.exclude,
            jobs: raw.jobs.map(usize::from),
            emit_mneme: raw.emit_mneme,
            emit_mneme_miner: raw.emit_mneme_miner,
            mneme_prev_state: raw.mneme_prev_state,
            mneme_decisions: raw.mneme_decisions,
            base_rev: raw.base_rev,
            scope: raw.scope,
            idempotency_key: raw.idempotency_key,
            features: FeatureRequests {
                parameterize: if raw.parameterize_closures {
                    ParameterizeMode::WithClosures {
                        max_params: usize::from(raw.max_params),
                    }
                } else if raw.parameterize {
                    ParameterizeMode::Enabled {
                        max_params: usize::from(raw.max_params),
                    }
                } else {
                    ParameterizeMode::Off
                },
                method_extraction: if raw.extract_traits {
                    MethodExtractionMode::CrossStructAndTrait
                } else if raw.extract_methods {
                    MethodExtractionMode::SameImplDelegate
                } else {
                    MethodExtractionMode::Off
                },
                inline_private: if raw.inline_cross_file {
                    PrivateInlineMode::InlineCrossFilePrivate
                } else if raw.inline_private {
                    PrivateInlineMode::InlineSingleFilePrivate
                } else {
                    PrivateInlineMode::KeepWrappers
                },
                cross_crate: if raw.cross_crate || raw.create_shared_crate {
                    CrossCrateMode::Enabled
                } else {
                    CrossCrateMode::Off
                },
                create_shared_crate: if raw.create_shared_crate {
                    CreateSharedCrateMode::Enabled
                } else {
                    CreateSharedCrateMode::Off
                },
                delegate_deps: if raw.delegate_deps {
                    DepDelegationMode::Enabled
                } else {
                    DepDelegationMode::Off
                },
                blocks: if raw.blocks || raw.extract_blocks {
                    BlockDetection::SubFunctionBlocks
                } else {
                    BlockDetection::Off
                },
                block_extraction: if raw.extract_blocks {
                    BlockExtractionMode::SameFileHelpers
                } else {
                    BlockExtractionMode::Off
                },
                semantic: if raw.semantic {
                    SemanticMode::LocalInference
                } else {
                    SemanticMode::Off
                },
                explain_diffs: if raw.explain_diffs {
                    DiffExplanation::Hunks
                } else {
                    DiffExplanation::Off
                },
                byte_savings: if raw.allow_additive {
                    ByteSavingsMode::AllowAdditive
                } else {
                    ByteSavingsMode::RequireShrinkage
                },
            },
            cache: CacheOptions {
                mode: if raw.no_cache {
                    CacheMode::Disabled
                } else {
                    CacheMode::Enabled
                },
                print_stats: raw.cache_stats,
                clear_first: raw.clear_cache,
            },
            ca_store: raw.ca_store,
            config: raw.config,
            save_baseline: raw.save_baseline,
            baseline: raw.baseline,
            scorecard: raw.scorecard,
            next_target: raw.next_target,
            emit_store_promotions: raw.emit_store_promotions,
            emit_cairn: raw.emit_cairn,
            max_cairn_proposals: usize::from(raw.max_cairn_proposals),
            emit_extract_dag: raw.emit_extract_dag,
            max_extract_bundles: usize::from(raw.max_extract_bundles),
            languages,
            deps: raw.deps,
            dep_scope: raw.dep_scope,
            include_private_deps: raw.include_private_deps,
            owned_orgs: raw.owned_org,
            offline: raw.offline,
            plan_shared_libs: raw.plan_shared_libs,
            build_fleet_index: raw.build_fleet_index,
            mir_manifests: raw.mir_manifest,
            fleet_index: raw.fleet_index,
            fail_on_fleet_seams: raw.fail_on_fleet_seams,
            emit_nickel_contracts: raw.emit_nickel_contracts,
            check_schema_drift: raw.check_schema_drift,
            fail_on_schema_drift: raw.fail_on_schema_drift,
            audit_arch: raw.audit_arch,
            find_algo_equiv: raw.find_algo_equiv,
            emit_lean_proofs: raw.emit_lean_proofs,
            find_semantic_drift: raw.find_semantic_drift,
            find_nickel_drift: raw.find_nickel_drift,
            fail_on_weaker_drift: raw.fail_on_weaker_drift,
            drift_include_cross_domain: raw.drift_include_cross_domain,
            fix_semantic_drift: raw.fix_semantic_drift,
            fix_all_drift: raw.fix_all_drift,
            diff_base: raw.diff_base,
            check_rust_nickel_drift: raw.check_rust_nickel_drift,
            fail_on_rust_nickel_drift: raw.fail_on_rust_nickel_drift,
            fail_on_weaker_rust_nickel_drift: raw.fail_on_weaker_rust_nickel_drift,
            fix_rust_nickel_drift: raw.fix_rust_nickel_drift,
            emit_lean_certs: raw.emit_lean_certs,
            emit_kani_harnesses: raw.emit_kani_harnesses,
            mir_json: raw.mir_json,
            use_compiler_lab_mir: raw.use_compiler_lab_mir,
            consolidate_algo_equiv: raw.consolidate_algo_equiv,
            auto_rustfmt: raw.auto_rustfmt,
            verify_compiler_lab: raw.verify_compiler_lab,
            verify_triple_kernel: raw.verify_triple_kernel,
            emit_kamacite_receipt: raw.emit_kamacite_receipt,
            use_kamacite_nickel: raw.use_kamacite_nickel,
            into_existing_crate: raw.into_crate.is_some(),
            shared_crate_name: raw.into_crate.or(raw.shared_crate_name),
            factor_shared_crate: !raw.no_factor_shared,
            synthesize_param_bases: !raw.no_synth_param_bases,
            emit_proof_cert: !raw.no_proof_cert,
            emit_witness_tests: !raw.no_witness_tests,
            fleet_leaf_repos: raw.fleet_leaf_repo,
            adopt_drift: raw.adopt_drift,
            respect_kiln_claims: raw.respect_kiln_claims,
            kiln_session: raw.kiln_session,
        }
    }
}

/// Flatten `--lang` choices into the scanned language set.
fn resolve_languages(choices: &[LanguageChoice]) -> BTreeSet<SourceLanguage> {
    if choices.is_empty() {
        return BTreeSet::from([SourceLanguage::Rust]);
    }
    choices
        .iter()
        .flat_map(|choice| match choice {
            LanguageChoice::All => SourceLanguage::ALL.to_vec(),
            LanguageChoice::One(lang) => vec![*lang],
        })
        .collect()
}

/// Parse process arguments, exiting with `clap`'s usage error (code 2) on failure.
pub fn parse_env() -> CliArgs {
    let cli: CliArgs = RawArgs::parse().into();
    if let Err(msg) = validate_mode_flags(&cli) {
        eprintln!("vein: {msg}");
        std::process::exit(2);
    }
    cli
}

/// Parse an explicit argument list (excluding the binary name) and validate mode/flag
/// compatibility.
#[cfg(test)]
fn parse_args_from<I>(args: I) -> Result<CliArgs, String>
where
    I: IntoIterator<Item = String>,
{
    let argv = std::iter::once("vein".to_owned()).chain(args);
    let cli: CliArgs = RawArgs::try_parse_from(argv)
        .map(CliArgs::from)
        .map_err(|e| e.to_string())?;
    validate_mode_flags(&cli)?;
    Ok(cli)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> CliArgs {
        parse_args_from(args.iter().map(|s| (*s).to_owned())).expect("valid CLI args")
    }

    #[test]
    fn extract_nickel_implies_dry_run_nickel_scanning_and_skips_rust_planning() {
        let cli = parse(&["--extract-nickel", "w/shared.ncl", "/tmp/repo-a"]);
        assert_eq!(cli.extract_mode, ExtractMode::DryRun);
        assert_eq!(cli.extract_nickel.as_deref(), Some("w/shared.ncl"));
        assert_eq!(cli.rust_extraction, RustExtraction::Skipped);
        assert!(cli.languages.contains(&SourceLanguage::Rust));
        assert!(cli.languages.contains(&SourceLanguage::Nickel));

        let cli = parse(&["--extract-nickel", "s.ncl", "--apply", "/tmp/repo-a"]);
        assert_eq!(cli.extract_mode, ExtractMode::Apply);
        assert_eq!(cli.rust_extraction, RustExtraction::Skipped);

        let cli = parse(&["--extract-nickel", "s.ncl", "--extract", "/tmp/repo-a"]);
        assert_eq!(cli.rust_extraction, RustExtraction::Planned);

        let cli = parse(&["--apply", "/tmp/repo-a"]);
        assert_eq!(cli.rust_extraction, RustExtraction::Planned);
        assert!(cli.extract_nickel.is_none());
        assert!(!cli.languages.contains(&SourceLanguage::Nickel));
    }

    #[test]
    fn single_repo_defaults_to_include_same_repo() {
        let cli = parse(&["/tmp/repo-a"]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn multi_repo_defaults_to_cross_repo_only() {
        let cli = parse(&["/tmp/repo-a", "/tmp/repo-b"]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::CrossRepoOnly
        );
    }

    #[test]
    fn explicit_flags_override_auto_policy() {
        let single_cross = parse(&["--cross-repo-only", "/tmp/repo-a"]);
        assert_eq!(
            single_cross.resolved_cross_repo_policy(),
            CrossRepoPolicy::CrossRepoOnly
        );

        let multi_same = parse(&["--include-same-repo", "/tmp/repo-a", "/tmp/repo-b"]);
        assert_eq!(
            multi_same.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn last_cross_repo_flag_wins_and_repeated_flags_are_accepted() {
        let cli = parse(&[
            "--include-same-repo",
            "--cross-repo-only",
            "--json",
            "--json",
            "/tmp/repo-a",
        ]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::CrossRepoOnly
        );
        assert_eq!(cli.format, OutputFormat::Json);

        let cli = parse(&[
            "--cross-repo-only",
            "--include-same-repo",
            "/tmp/a",
            "/tmp/b",
        ]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn extract_and_fix_flags_default_to_dry_run_and_support_apply_verify() {
        let dry = parse(&["--extract", "/tmp/repo-a"]);
        assert_eq!(dry.extract_mode, ExtractMode::DryRun);
        assert_eq!(dry.verify_mode, VerifyMode::Off);

        let fix_alias = parse(&["--fix", "/tmp/repo-a"]);
        assert_eq!(fix_alias.extract_mode, ExtractMode::DryRun);

        let applied = parse(&[
            "--extract",
            "--apply",
            "--verify",
            "--extract-to",
            "src/vein_shared.rs",
            "/tmp/repo-a",
        ]);
        assert_eq!(applied.extract_mode, ExtractMode::Apply);
        assert_eq!(applied.verify_mode, VerifyMode::CargoCheck);
        assert_eq!(applied.extract_to.as_deref(), Some("src/vein_shared.rs"));

        let custom = parse(&["--apply", "--verify-cmd", "cargo test", "/tmp/repo-a"]);
        assert_eq!(custom.extract_mode, ExtractMode::Apply);
        assert_eq!(
            custom.verify_mode,
            VerifyMode::CustomCommand("cargo test".to_owned())
        );

        // `--verify-cmd` wins over `--verify` regardless of order.
        let both = parse(&["--verify-cmd", "true", "--verify", "/tmp/repo-a"]);
        assert_eq!(
            both.verify_mode,
            VerifyMode::CustomCommand("true".to_owned())
        );

        let extract_to_only = parse(&["--extract-to", "src/x.rs", "/tmp/repo-a"]);
        assert_eq!(extract_to_only.extract_mode, ExtractMode::DryRun);
    }

    #[test]
    fn numeric_and_mneme_flags_parse_with_defaults() {
        let defaults = parse(&["/tmp/repo-a"]);
        assert!((defaults.min_jaccard - 0.30).abs() < 1e-12);
        assert!((defaults.min_containment - 0.55).abs() < 1e-12);
        assert_eq!(defaults.max_matches, 40);
        assert_eq!(defaults.scope, "project:onix-engineering");
        assert_eq!(defaults.idempotency_key, "vein-scan-1");
        assert_eq!(defaults.base_rev, "");

        let cli = parse(&[
            "--min-jaccard",
            "0.4",
            "--min-containment",
            "0.6",
            "--max-matches",
            "7",
            "--emit-mneme",
            "out.json",
            "--base-rev",
            "abc123",
            "--scope",
            "team:x",
            "--idempotency-key",
            "k1",
            "/tmp/repo-a",
        ]);
        assert!((cli.min_jaccard - 0.4).abs() < 1e-12);
        assert!((cli.min_containment - 0.6).abs() < 1e-12);
        assert_eq!(cli.max_matches, 7);
        assert_eq!(cli.emit_mneme, Some(PathBuf::from("out.json")));
        assert_eq!(cli.base_rev, "abc123");
        assert_eq!(cli.scope, "team:x");
        assert_eq!(cli.idempotency_key, "k1");
    }

    #[test]
    fn new_walk_and_tuning_flags_parse() {
        let cli = parse(&[
            "--include-tests",
            "--exclude",
            "generated/**",
            "--exclude",
            "legacy",
            "--min-tokens",
            "30",
            "--jobs",
            "4",
            "/tmp/repo-a",
        ]);
        assert!(cli.include_tests);
        assert_eq!(
            cli.excludes,
            vec!["generated/**".to_owned(), "legacy".to_owned()]
        );
        assert_eq!(cli.min_tokens, Some(30));
        assert_eq!(cli.jobs, Some(4));
    }

    #[test]
    fn feature_flags_default_off_and_parse() {
        let defaults = parse(&["/tmp/repo-a"]);
        assert!(defaults.features.requested_flags().is_empty());
        assert_eq!(defaults.features.parameterize, ParameterizeMode::Off);

        let cli = parse(&[
            "--parameterize",
            "--extract-methods",
            "--inline-private",
            "--blocks",
            "--explain-diffs",
            "/tmp/repo-a",
        ]);
        assert_eq!(
            cli.features,
            FeatureRequests {
                parameterize: ParameterizeMode::Enabled { max_params: 4 },
                method_extraction: MethodExtractionMode::SameImplDelegate,
                inline_private: PrivateInlineMode::InlineSingleFilePrivate,
                cross_crate: CrossCrateMode::Off,
                create_shared_crate: CreateSharedCrateMode::Off,
                delegate_deps: DepDelegationMode::Off,
                blocks: BlockDetection::SubFunctionBlocks,
                block_extraction: BlockExtractionMode::Off,
                semantic: SemanticMode::Off,
                explain_diffs: DiffExplanation::Hunks,
                byte_savings: ByteSavingsMode::RequireShrinkage,
            }
        );
        assert_eq!(
            cli.features.requested_flags(),
            [
                "--parameterize --max-params 4",
                "--extract-methods",
                "--inline-private",
                "--blocks",
                "--explain-diffs",
            ]
        );

        let tuned = parse(&["--max-params", "2", "--parameterize", "/tmp/repo-a"]);
        assert_eq!(
            tuned.features.parameterize,
            ParameterizeMode::Enabled { max_params: 2 }
        );
        // `--max-params` is meaningless without `--parameterize`, and must be positive.
        assert!(parse_args_from(["--max-params", "2", "/tmp/a"].map(str::to_owned)).is_err());
        assert!(
            parse_args_from(["--parameterize", "--max-params", "0", "/tmp/a"].map(str::to_owned))
                .is_err()
        );
    }

    #[test]
    fn wave5_extraction_flags_resolve_to_their_supersets() {
        let cli = parse(&[
            "--parameterize-closures",
            "--max-params",
            "3",
            "--extract-methods",
            "--extract-traits",
            "--extract-blocks",
            "--semantic",
            "/tmp/repo-a",
        ]);
        assert_eq!(
            cli.features.parameterize,
            ParameterizeMode::WithClosures { max_params: 3 }
        );
        assert_eq!(
            cli.features.method_extraction,
            MethodExtractionMode::CrossStructAndTrait
        );
        // `--extract-blocks` needs block units, so it turns on `--blocks`.
        assert_eq!(cli.features.blocks, BlockDetection::SubFunctionBlocks);
        assert_eq!(
            cli.features.block_extraction,
            BlockExtractionMode::SameFileHelpers
        );
        assert_eq!(cli.features.semantic, SemanticMode::LocalInference);
        assert_eq!(
            cli.features.requested_flags(),
            [
                "--parameterize-closures --max-params 3",
                "--extract-traits",
                "--blocks",
                "--extract-blocks",
                "--semantic",
            ]
        );
        // Closures win over plain literal parameterization regardless of order.
        let both = parse(&["--parameterize-closures", "--parameterize", "/tmp/a"]);
        assert_eq!(
            both.features.parameterize,
            ParameterizeMode::WithClosures { max_params: 4 }
        );
    }

    #[test]
    fn lang_defaults_to_rust_and_accepts_lists_aliases_and_all() {
        use SourceLanguage::*;
        assert_eq!(parse(&["/tmp/a"]).languages, BTreeSet::from([Rust]));
        assert_eq!(
            parse(&["--lang", "py,ts,NIX,lean4", "/tmp/a"]).languages,
            BTreeSet::from([Nix, Python, TypeScript, Lean])
        );
        assert_eq!(
            parse(&["--lang", "rust,all", "/tmp/a"]).languages,
            BTreeSet::from(SourceLanguage::ALL)
        );
        // Repeated `--lang` flags accumulate, like `--exclude`.
        assert_eq!(
            parse(&["--lang", "py", "--lang", "ncl", "/tmp/a"]).languages,
            BTreeSet::from([Nickel, Python])
        );
        for bad in ["cobol", "", "rust,"] {
            assert!(
                parse_args_from(["--lang", bad, "/tmp/a"].map(str::to_owned)).is_err(),
                "{bad:?} must be rejected"
            );
        }
    }

    #[test]
    fn cache_flags_parse_with_cache_enabled_by_default() {
        assert_eq!(
            parse(&["/tmp/repo-a"]).cache,
            CacheOptions {
                mode: CacheMode::Enabled,
                print_stats: false,
                clear_first: false,
            }
        );
        assert_eq!(
            parse(&[
                "--no-cache",
                "--cache-stats",
                "--clear-cache",
                "/tmp/repo-a"
            ])
            .cache,
            CacheOptions {
                mode: CacheMode::Disabled,
                print_stats: true,
                clear_first: true,
            }
        );
    }

    #[test]
    fn invalid_invocations_are_rejected() {
        assert!(parse_args_from(Vec::<String>::new()).is_err());
        assert!(parse_args_from(["--bogus".to_owned(), "/tmp/a".to_owned()]).is_err());
        assert!(
            parse_args_from([
                "--max-matches".to_owned(),
                "x".to_owned(),
                "/tmp/a".to_owned()
            ])
            .is_err()
        );
        assert!(
            parse_args_from(["--jobs".to_owned(), "0".to_owned(), "/tmp/a".to_owned()]).is_err()
        );
    }

    #[test]
    fn wave8_dep_and_shared_lib_flags_parse_with_safe_defaults() {
        let defaults = parse(&["/tmp/repo-a"]);
        assert_eq!(defaults.deps, DepsMode::None);
        assert_eq!(defaults.dep_scope, DepMatchScope::FirstPartyVsDeps);
        assert!(!defaults.include_private_deps);
        assert!(!defaults.dep_public_only());
        assert!(defaults.owned_orgs.is_empty());
        assert!(!defaults.offline);
        assert!(!defaults.plan_shared_libs);
        assert_eq!(defaults.features.cross_crate, CrossCrateMode::Off);
        assert_eq!(
            defaults.features.create_shared_crate,
            CreateSharedCrateMode::Off
        );

        let direct = parse(&[
            "--deps",
            "direct",
            "--offline",
            "--owned-org",
            "OnixResearch",
            "--owned-org",
            "onixcomputer",
            "--plan-shared-libs",
            "/tmp/repo-a",
        ]);
        assert_eq!(direct.deps, DepsMode::Direct);
        assert_eq!(direct.dep_scope, DepMatchScope::FirstPartyVsDeps);
        assert!(!direct.include_private_deps);
        assert!(direct.dep_public_only());
        assert_eq!(
            direct.owned_orgs,
            vec!["OnixResearch".to_owned(), "onixcomputer".to_owned()]
        );
        assert!(direct.offline);
        assert!(direct.plan_shared_libs);

        let all_private = parse(&[
            "--deps",
            "transitive",
            "--dep-scope",
            "all",
            "--include-private-deps",
            "/tmp/repo-a",
        ]);
        assert_eq!(all_private.deps, DepsMode::Transitive);
        assert_eq!(all_private.dep_scope, DepMatchScope::IncludeDepVsDep);
        assert!(all_private.include_private_deps);
        assert!(!all_private.dep_public_only());

        let owned = parse(&["--deps", "owned", "/tmp/repo-a"]);
        assert_eq!(owned.deps, DepsMode::Owned);
        assert!(owned.dep_public_only());

        // `--create-shared-crate` implies `--cross-crate`.
        let create = parse(&["--create-shared-crate", "/tmp/repo-a"]);
        assert_eq!(create.features.cross_crate, CrossCrateMode::Enabled);
        assert_eq!(
            create.features.create_shared_crate,
            CreateSharedCrateMode::Enabled
        );
        assert_eq!(
            create.features.requested_flags(),
            ["--cross-crate", "--create-shared-crate"]
        );

        // Invalid values for `--deps` and `--dep-scope` are rejected.
        assert!(parse_args_from(["--deps", "bogus", "/tmp/a"].map(str::to_owned)).is_err());
        assert!(parse_args_from(["--dep-scope", "bogus", "/tmp/a"].map(str::to_owned)).is_err());
    }

    #[test]
    fn wave9_delegate_deps_and_extract_dag_flags_parse() {
        let defaults = parse(&["/tmp/repo-a"]);
        assert_eq!(defaults.features.delegate_deps, DepDelegationMode::Off);
        assert!(defaults.emit_extract_dag.is_none());
        assert_eq!(defaults.max_extract_bundles, 5);
        assert_eq!(defaults.extract_mode, ExtractMode::Off);

        let delegated = parse(&[
            "--deps",
            "direct",
            "--extract",
            "--delegate-deps",
            "/tmp/repo-a",
        ]);
        assert_eq!(delegated.extract_mode, ExtractMode::DryRun);
        assert_eq!(delegated.features.delegate_deps, DepDelegationMode::Enabled);
        assert_eq!(delegated.features.requested_flags(), ["--delegate-deps"]);

        let dag = parse(&[
            "--emit-extract-dag",
            "/tmp/out-dag",
            "--max-extract-bundles",
            "3",
            "/tmp/repo-a",
            "/tmp/repo-b",
        ]);
        assert_eq!(dag.emit_extract_dag, Some(PathBuf::from("/tmp/out-dag")));
        assert_eq!(dag.max_extract_bundles, 3);
        assert_eq!(dag.extract_mode, ExtractMode::Off);

        // `--max-extract-bundles` must be >= 1.
        assert!(
            parse_args_from(["--max-extract-bundles", "0", "/tmp/a"].map(str::to_owned)).is_err()
        );
        assert!(
            parse_args_from(["--max-extract-bundles", "abc", "/tmp/a"].map(str::to_owned)).is_err()
        );
    }

    #[test]
    fn wave11_verify_auto_and_apply_edits_flags_parse() {
        let auto = parse(&["--extract", "--apply", "--verify-auto", "/tmp/repo-a"]);
        assert_eq!(auto.extract_mode, ExtractMode::Apply);
        assert_eq!(auto.verify_mode, VerifyMode::Auto);
        assert!(auto.apply_edits.is_none());

        // `--verify-auto` conflicts cleanly with `--verify` and `--verify-cmd`.
        assert!(
            parse_args_from(["--verify-auto", "--verify", "/tmp/a"].map(str::to_owned)).is_err()
        );
        assert!(
            parse_args_from(["--verify-auto", "--verify-cmd", "true", "/tmp/a"].map(str::to_owned))
                .is_err()
        );

        // `--apply-edits` defaults the target directory to `.` when omitted.
        let default_dir = parse(&["--apply-edits", "edits.json", "--verify-auto"]);
        assert_eq!(default_dir.apply_edits, Some(PathBuf::from("edits.json")));
        assert_eq!(default_dir.repos, vec![PathBuf::from(".")]);
        assert_eq!(default_dir.verify_mode, VerifyMode::Auto);

        // Explicit target repo directory overrides the `.` default.
        let explicit_dir = parse(&["--apply-edits", "edits.json", "--json", "/tmp/consumer"]);
        assert_eq!(explicit_dir.apply_edits, Some(PathBuf::from("edits.json")));
        assert_eq!(explicit_dir.repos, vec![PathBuf::from("/tmp/consumer")]);
        assert_eq!(explicit_dir.format, OutputFormat::Json);
    }

    #[test]
    fn wave13_lean_extraction_verify_lake_and_elab_flags_parse() {
        let lean_ext = parse(&["--extract-lean", "lean/Shared.lean", "/tmp/lean-repo"]);
        assert_eq!(lean_ext.extract_mode, ExtractMode::DryRun);
        assert_eq!(lean_ext.rust_extraction, RustExtraction::Skipped);
        assert_eq!(lean_ext.extract_lean.as_deref(), Some("lean/Shared.lean"));
        assert_eq!(lean_ext.languages, BTreeSet::from([SourceLanguage::Lean]));

        let mixed_ext = parse(&[
            "--extract",
            "--extract-lean",
            "lean/Shared.lean",
            "/tmp/hybrid-repo",
        ]);
        assert_eq!(mixed_ext.rust_extraction, RustExtraction::Planned);
        assert!(mixed_ext.languages.contains(&SourceLanguage::Rust));
        assert!(mixed_ext.languages.contains(&SourceLanguage::Lean));

        let lean_apply = parse(&[
            "--extract-lean",
            "lean/Shared.lean",
            "--apply",
            "--verify-lake",
            "/tmp/lean-repo",
        ]);
        assert_eq!(lean_apply.extract_mode, ExtractMode::Apply);
        assert_eq!(lean_apply.verify_mode, VerifyMode::LakeCheck);

        // `--verify-lake` conflicts cleanly with `--verify`, `--verify-auto`, `--verify-vermilion`, and `--verify-cmd`.
        assert!(
            parse_args_from(["--verify-lake", "--verify", "/tmp/a"].map(str::to_owned)).is_err()
        );
        assert!(
            parse_args_from(["--verify-lake", "--verify-auto", "/tmp/a"].map(str::to_owned))
                .is_err()
        );
        assert!(
            parse_args_from(["--verify-lake", "--verify-vermilion", "/tmp/a"].map(str::to_owned))
                .is_err()
        );
        assert!(
            parse_args_from(["--verify-lake", "--verify-cmd", "true", "/tmp/a"].map(str::to_owned))
                .is_err()
        );

        let vrml_apply = parse(&[
            "--extract",
            "--apply",
            "--verify-vermilion",
            "/tmp/verus-repo",
        ]);
        assert_eq!(vrml_apply.verify_mode, VerifyMode::VermilionCheck);

        // `--emit-lean-dumper` and `--lean-elab-json` do not require a positional repo dir.
        let dumper = parse(&["--emit-lean-dumper", "/tmp/DumpElab.lean"]);
        assert_eq!(
            dumper.emit_lean_dumper,
            Some(PathBuf::from("/tmp/DumpElab.lean"))
        );
        assert!(dumper.repos.is_empty());

        let elab = parse(&["--lean-elab-json", "/tmp/elab.json", "--json"]);
        assert_eq!(elab.lean_elab_json, vec![PathBuf::from("/tmp/elab.json")]);
        assert!(elab.languages.contains(&SourceLanguage::Lean));
        assert_eq!(
            elab.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn wave14_emit_lean_proofs_and_verify_lake_flags_parse() {
        let emit = parse(&[
            "--json",
            "--find-algo-equiv",
            "--emit-lean-proofs",
            "/tmp/lean-proofs",
            "--verify-lake",
            "/tmp/rust-repo",
        ]);
        assert!(emit.find_algo_equiv);
        assert_eq!(
            emit.emit_lean_proofs,
            Some(PathBuf::from("/tmp/lean-proofs"))
        );
        assert_eq!(emit.verify_mode, VerifyMode::LakeCheck);
        assert_eq!(emit.format, OutputFormat::Json);

        // `--emit-lean-proofs` requires `--find-algo-equiv`.
        assert!(
            parse_args_from(["--emit-lean-proofs", "/tmp/out", "/tmp/a"].map(str::to_owned))
                .is_err()
        );
    }

    #[test]
    fn wave21_drift_consolidate_and_kiln_flags_parse() {
        let drift = parse(&[
            "--find-semantic-drift",
            "--fail-on-weaker-drift",
            "--respect-kiln-claims",
            "--kiln-session",
            "sess-1",
            "/tmp/repo",
        ]);
        assert!(drift.find_semantic_drift);
        assert!(drift.fail_on_weaker_drift);
        assert!(drift.respect_kiln_claims);
        assert_eq!(drift.kiln_session.as_deref(), Some("sess-1"));

        let cons = parse(&[
            "--consolidate-algo-equiv",
            "--into-crate",
            "crunch-digest-core",
            "--no-factor-shared",
            "--inline-private",
            "/tmp/repo",
        ]);
        assert!(cons.consolidate_algo_equiv);
        assert!(cons.into_existing_crate);
        assert_eq!(
            cons.shared_crate_name.as_deref(),
            Some("crunch-digest-core")
        );
        assert!(!cons.factor_shared_crate);
        assert_eq!(
            cons.features.inline_private,
            PrivateInlineMode::InlineSingleFilePrivate
        );

        let default_cons = parse(&["--consolidate-algo-equiv", "/tmp/repo"]);
        assert!(default_cons.factor_shared_crate);
        assert!(!default_cons.into_existing_crate);

        // Flag dependency & conflict checks.
        assert!(
            parse_args_from(["--fail-on-weaker-drift", "/tmp/repo"].map(str::to_owned)).is_err()
        );
        assert!(
            parse_args_from(["--into-crate", "shared", "/tmp/repo"].map(str::to_owned)).is_err()
        );
        assert!(
            parse_args_from(
                [
                    "--consolidate-algo-equiv",
                    "--into-crate",
                    "a",
                    "--shared-crate-name",
                    "b",
                    "/tmp/repo"
                ]
                .map(str::to_owned)
            )
            .is_err()
        );
        assert!(parse_args_from(["--kiln-session", "s", "/tmp/repo"].map(str::to_owned)).is_err());
    }

    #[test]
    fn wave22_proof_crate_drift_domain_and_fleet_leaf_flags_parse() {
        let drift = parse(&[
            "--find-semantic-drift",
            "--fail-on-weaker-drift",
            "--drift-include-cross-domain",
            "/tmp/repo",
        ]);
        assert!(drift.drift_include_cross_domain);

        let cons = parse(&[
            "--consolidate-algo-equiv",
            "--no-proof-cert",
            "--no-witness-tests",
            "--no-synth-param-bases",
            "--fleet-leaf-repo",
            "/tmp/leaf-a",
            "--fleet-leaf-repo",
            "/tmp/leaf-b",
            "/tmp/repo",
        ]);
        assert!(!cons.emit_proof_cert);
        assert!(!cons.emit_witness_tests);
        assert!(!cons.synthesize_param_bases);
        assert_eq!(
            cons.fleet_leaf_repos,
            vec![PathBuf::from("/tmp/leaf-a"), PathBuf::from("/tmp/leaf-b")]
        );

        let default_cons = parse(&["--consolidate-algo-equiv", "/tmp/repo"]);
        assert!(default_cons.emit_proof_cert);
        assert!(default_cons.emit_witness_tests);
        assert!(default_cons.synthesize_param_bases);
        assert!(default_cons.fleet_leaf_repos.is_empty());

        assert!(
            parse_args_from(["--drift-include-cross-domain", "/tmp/repo"].map(str::to_owned))
                .is_err()
        );
        assert!(parse_args_from(["--no-proof-cert", "/tmp/repo"].map(str::to_owned)).is_err());
        assert!(
            parse_args_from(["--fleet-leaf-repo", "/tmp/leaf", "/tmp/repo"].map(str::to_owned))
                .is_err()
        );
    }

    #[test]
    fn wave23_rust_nickel_diff_base_kani_mir_and_rising_tide_flags_parse() {
        let rn = parse(&[
            "--check-rust-nickel-drift",
            "--fail-on-rust-nickel-drift",
            "--fail-on-weaker-rust-nickel-drift",
            "--diff-base",
            "origin/main",
            "/tmp/repo",
        ]);
        assert!(rn.check_rust_nickel_drift);
        assert!(rn.fail_on_rust_nickel_drift);
        assert!(rn.fail_on_weaker_rust_nickel_drift);
        assert_eq!(rn.diff_base.as_deref(), Some("origin/main"));

        let algo = parse(&[
            "--find-algo-equiv",
            "--emit-kani-harnesses",
            "/tmp/kani",
            "--mir-json",
            "/tmp/mir.json",
            "/tmp/repo",
        ]);
        assert_eq!(algo.emit_kani_harnesses, Some(PathBuf::from("/tmp/kani")));
        assert_eq!(algo.mir_json, vec![PathBuf::from("/tmp/mir.json")]);

        let cons = parse(&[
            "--consolidate-algo-equiv",
            "--auto-rustfmt",
            "--verify-compiler-lab",
            "--emit-kamacite-receipt",
            "/tmp/receipt.json",
            "/tmp/repo",
        ]);
        assert!(cons.auto_rustfmt);
        assert!(cons.verify_compiler_lab);
        assert_eq!(
            cons.emit_kamacite_receipt,
            Some(PathBuf::from("/tmp/receipt.json"))
        );

        assert!(
            parse_args_from(["--fail-on-rust-nickel-drift", "/tmp/repo"].map(str::to_owned))
                .is_err()
        );
        assert!(
            parse_args_from(["--emit-kani-harnesses", "/tmp/k", "/tmp/repo"].map(str::to_owned))
                .is_err()
        );
        assert!(
            parse_args_from(["--verify-compiler-lab", "/tmp/repo"].map(str::to_owned)).is_err()
        );

        let fix_dry = parse(&[
            "--check-rust-nickel-drift",
            "--fix-rust-nickel-drift",
            "/tmp/repo",
        ]);
        assert!(fix_dry.fix_rust_nickel_drift);
        assert_eq!(fix_dry.extract_mode, ExtractMode::Off);

        let fix_apply = parse(&[
            "--check-rust-nickel-drift",
            "--fix-rust-nickel-drift",
            "--apply",
            "/tmp/repo",
        ]);
        assert!(fix_apply.fix_rust_nickel_drift);
        assert_eq!(fix_apply.extract_mode, ExtractMode::Apply);

        assert!(
            parse_args_from(["--fix-rust-nickel-drift", "/tmp/repo"].map(str::to_owned)).is_err()
        );

        let rn_certs = parse(&[
            "--check-rust-nickel-drift",
            "--emit-lean-certs",
            "/tmp/RustNickelEquivCerts.lean",
            "--verify-compiler-lab",
            "--emit-kamacite-receipt",
            "/tmp/rn-receipt.json",
            "/tmp/repo",
        ]);
        assert!(rn_certs.check_rust_nickel_drift);
        assert_eq!(
            rn_certs.emit_lean_certs,
            Some(PathBuf::from("/tmp/RustNickelEquivCerts.lean"))
        );
        assert!(rn_certs.verify_compiler_lab);
        assert_eq!(
            rn_certs.emit_kamacite_receipt,
            Some(PathBuf::from("/tmp/rn-receipt.json"))
        );

        // `--emit-lean-certs` requires `--check-rust-nickel-drift`.
        assert!(
            parse_args_from(["--emit-lean-certs", "/tmp/c.lean", "/tmp/repo"].map(str::to_owned))
                .is_err()
        );
        // `--verify-compiler-lab` and `--emit-kamacite-receipt` require either
        // `--consolidate-algo-equiv` or `--emit-lean-certs`.
        assert!(
            parse_args_from(
                [
                    "--check-rust-nickel-drift",
                    "--verify-compiler-lab",
                    "/tmp/repo"
                ]
                .map(str::to_owned)
            )
            .is_err()
        );
        assert!(
            parse_args_from(
                [
                    "--check-rust-nickel-drift",
                    "--emit-kamacite-receipt",
                    "/tmp/r.json",
                    "/tmp/repo"
                ]
                .map(str::to_owned)
            )
            .is_err()
        );
    }

    fn parse_err(args: &[&str]) -> String {
        parse_args_from(args.iter().map(|s| (*s).to_owned()))
            .expect_err(&format!("expected CLI error for {args:?}"))
    }

    #[test]
    fn wave37_resolve_mode_covers_all_13_modes() {
        assert_eq!(parse(&["/tmp/r"]).resolve_mode(), Ok(CliMode::Scan));
        assert_eq!(
            parse(&["--emit-lean-dumper", "/tmp/d.lean"]).resolve_mode(),
            Ok(CliMode::EmitLeanDumper)
        );
        assert_eq!(
            parse(&["--apply-edits", "/tmp/e.json"]).resolve_mode(),
            Ok(CliMode::ApplyEdits)
        );
        assert_eq!(
            parse(&["--build-fleet-index", "/tmp/idx.json", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::BuildFleetIndex)
        );
        assert_eq!(
            parse(&["--fleet-index", "/tmp/idx.json", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::FleetIndex)
        );
        assert_eq!(
            parse(&["--emit-nickel-contracts", "/tmp/out", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::EmitNickelContracts)
        );
        assert_eq!(
            parse(&["--check-schema-drift", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::CheckSchemaDrift)
        );
        assert_eq!(
            parse(&["--audit-arch", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::AuditArch)
        );
        assert_eq!(
            parse(&["--fix-all-drift", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::FixAllDrift)
        );
        assert_eq!(
            parse(&["--check-rust-nickel-drift", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::CheckRustNickelDrift)
        );
        assert_eq!(
            parse(&["--find-algo-equiv", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::FindAlgoEquiv)
        );
        assert_eq!(
            parse(&["--find-semantic-drift", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::FindSemanticDrift)
        );
        assert_eq!(
            parse(&["--consolidate-algo-equiv", "/tmp/r"]).resolve_mode(),
            Ok(CliMode::ConsolidateAlgoEquiv)
        );
    }

    #[test]
    fn wave37_mutually_exclusive_modes_fail_closed() {
        let pairs: &[(&[&str], &str, &str)] = &[
            (
                &["--fix-all-drift", "--consolidate-algo-equiv", "/tmp/r"],
                "--fix-all-drift",
                "--consolidate-algo-equiv",
            ),
            (
                &["--find-semantic-drift", "--find-algo-equiv", "/tmp/r"],
                "--find-algo-equiv",
                "--find-semantic-drift",
            ),
            (
                &["--audit-arch", "--check-schema-drift", "/tmp/r"],
                "--check-schema-drift",
                "--audit-arch",
            ),
            (
                &[
                    "--emit-lean-dumper",
                    "/tmp/d.lean",
                    "--audit-arch",
                    "/tmp/r",
                ],
                "--emit-lean-dumper",
                "--audit-arch",
            ),
            (
                &[
                    "--apply-edits",
                    "/tmp/e.json",
                    "--check-rust-nickel-drift",
                    "/tmp/r",
                ],
                "--apply-edits",
                "--check-rust-nickel-drift",
            ),
            (
                &[
                    "--emit-nickel-contracts",
                    "/tmp/out",
                    "--check-schema-drift",
                    "/tmp/r",
                ],
                "--emit-nickel-contracts",
                "--check-schema-drift",
            ),
            (
                &[
                    "--fleet-index",
                    "/tmp/idx.json",
                    "--find-semantic-drift",
                    "/tmp/r",
                ],
                "--fleet-index",
                "--find-semantic-drift",
            ),
            (
                &["--fix-all-drift", "--check-rust-nickel-drift", "/tmp/r"],
                "--fix-all-drift",
                "--check-rust-nickel-drift",
            ),
        ];
        for (args, flag_a, flag_b) in pairs {
            let err = parse_err(args);
            assert!(
                err.contains("mutually exclusive") && err.contains(flag_a) && err.contains(flag_b),
                "unexpected error for {args:?}: {err}"
            );
        }

        // `--build-fleet-index` + `--fleet-index` is rejected by clap directly.
        assert!(
            parse_args_from(
                [
                    "--build-fleet-index",
                    "/tmp/a.json",
                    "--fleet-index",
                    "/tmp/b.json",
                    "/tmp/r",
                ]
                .map(str::to_owned)
            )
            .is_err()
        );
    }

    #[test]
    fn wave37_extract_flags_rejected_on_specialized_modes() {
        for args in [
            &["--extract", "--audit-arch", "/tmp/r"][..],
            &["--extract", "--apply", "--consolidate-algo-equiv", "/tmp/r"][..],
            &[
                "--extract-to",
                "src/shared.rs",
                "--find-algo-equiv",
                "/tmp/r",
            ][..],
            &[
                "--extract-nickel",
                "w/shared.ncl",
                "--check-schema-drift",
                "/tmp/r",
            ][..],
            &[
                "--extract-lean",
                "lean/Shared.lean",
                "--fix-all-drift",
                "/tmp/r",
            ][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("cannot be combined with"),
                "unexpected error for {args:?}: {err}"
            );
        }
    }

    #[test]
    fn wave37_diff_base_mode_validation() {
        // Supported modes.
        for args in [
            &["--diff-base", "HEAD", "/tmp/r"][..],
            &["--extract", "--diff-base", "HEAD", "/tmp/r"][..],
            &["--find-semantic-drift", "--diff-base", "HEAD", "/tmp/r"][..],
            &["--find-algo-equiv", "--diff-base", "HEAD", "/tmp/r"][..],
            &["--consolidate-algo-equiv", "--diff-base", "HEAD", "/tmp/r"][..],
            &["--check-rust-nickel-drift", "--diff-base", "HEAD", "/tmp/r"][..],
            &["--fix-all-drift", "--diff-base", "HEAD", "/tmp/r"][..],
        ] {
            assert_eq!(parse(args).diff_base.as_deref(), Some("HEAD"));
        }

        // Unsupported modes.
        for args in [
            &["--audit-arch", "--diff-base", "HEAD", "/tmp/r"][..],
            &["--check-schema-drift", "--diff-base", "HEAD", "/tmp/r"][..],
            &[
                "--build-fleet-index",
                "/tmp/idx.json",
                "--diff-base",
                "HEAD",
                "/tmp/r",
            ][..],
            &[
                "--fleet-index",
                "/tmp/idx.json",
                "--diff-base",
                "HEAD",
                "/tmp/r",
            ][..],
            &["--apply-edits", "/tmp/e.json", "--diff-base", "HEAD"][..],
            &[
                "--emit-nickel-contracts",
                "/tmp/out",
                "--diff-base",
                "HEAD",
                "/tmp/r",
            ][..],
            &["--emit-lean-dumper", "/tmp/d.lean", "--diff-base", "HEAD"][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("--diff-base is not supported with"),
                "unexpected error for {args:?}: {err}"
            );
        }
    }

    #[test]
    fn wave37_apply_mode_validation() {
        // Supported apply-capable invocations.
        for args in [
            &["--apply", "/tmp/r"][..],
            &["--extract", "--apply", "/tmp/r"][..],
            &["--extract-to", "src/s.rs", "--apply", "/tmp/r"][..],
            &["--extract-nickel", "w/s.ncl", "--apply", "/tmp/r"][..],
            &["--extract-lean", "lean/S.lean", "--apply", "/tmp/r"][..],
            &["--fix-all-drift", "--apply", "/tmp/r"][..],
            &["--consolidate-algo-equiv", "--apply", "/tmp/r"][..],
            &[
                "--find-semantic-drift",
                "--fix-semantic-drift",
                "--apply",
                "/tmp/r",
            ][..],
            &[
                "--check-rust-nickel-drift",
                "--fix-rust-nickel-drift",
                "--apply",
                "/tmp/r",
            ][..],
        ] {
            assert_eq!(parse(args).extract_mode, ExtractMode::Apply);
        }

        // Unsupported `--apply` combinations.
        let sem_err = parse_err(&["--find-semantic-drift", "--apply", "/tmp/r"]);
        assert!(sem_err.contains("--fix-semantic-drift"), "{sem_err}");

        let rn_err = parse_err(&["--check-rust-nickel-drift", "--apply", "/tmp/r"]);
        assert!(rn_err.contains("--fix-rust-nickel-drift"), "{rn_err}");

        for args in [
            &["--audit-arch", "--apply", "/tmp/r"][..],
            &["--check-schema-drift", "--apply", "/tmp/r"][..],
            &["--find-algo-equiv", "--apply", "/tmp/r"][..],
            &["--build-fleet-index", "/tmp/idx.json", "--apply", "/tmp/r"][..],
            &["--fleet-index", "/tmp/idx.json", "--apply", "/tmp/r"][..],
            &["--apply-edits", "/tmp/e.json", "--apply"][..],
            &["--emit-nickel-contracts", "/tmp/out", "--apply", "/tmp/r"][..],
            &["--emit-lean-dumper", "/tmp/d.lean", "--apply"][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("--apply is not supported with"),
                "unexpected error for {args:?}: {err}"
            );
        }
    }

    #[test]
    fn scorecard_and_next_target_flags_only_allowed_in_scan_mode() {
        assert!(parse(&["--scorecard", "/tmp/r"]).scorecard);
        assert!(parse(&["--next-target", "/tmp/r"]).next_target);
        assert!(parse(&["--emit-store-promotions", "/tmp/r"]).emit_store_promotions);
        let err = parse_err(&["--audit-arch", "--scorecard", "/tmp/r"]);
        assert!(
            err.contains("--scorecard is only supported in default scan mode"),
            "{err}"
        );
        let err2 = parse_err(&["--audit-arch", "--next-target", "/tmp/r"]);
        assert!(
            err2.contains("--next-target is only supported in default scan mode"),
            "{err2}"
        );
        let err3 = parse_err(&["--audit-arch", "--emit-store-promotions", "/tmp/r"]);
        assert!(
            err3.contains("--emit-store-promotions is only supported in default scan mode"),
            "{err3}"
        );
    }

    #[test]
    fn wave37_baseline_and_save_baseline_only_allowed_in_scan_mode() {
        // Supported in default scan (and scan + extract).
        assert!(
            parse(&["--baseline", "/tmp/b.json", "/tmp/r"])
                .baseline
                .is_some()
        );
        assert!(
            parse(&["--save-baseline", "/tmp/b.json", "/tmp/r"])
                .save_baseline
                .is_some()
        );
        assert!(
            parse(&["--extract", "--baseline", "/tmp/b.json", "/tmp/r"])
                .baseline
                .is_some()
        );

        let specialized: &[&[&str]] = &[
            &["--emit-lean-dumper", "/tmp/d.lean"],
            &["--apply-edits", "/tmp/e.json"],
            &["--build-fleet-index", "/tmp/idx.json", "/tmp/r"],
            &["--fleet-index", "/tmp/idx.json", "/tmp/r"],
            &["--emit-nickel-contracts", "/tmp/out", "/tmp/r"],
            &["--check-schema-drift", "/tmp/r"],
            &["--audit-arch", "/tmp/r"],
            &["--fix-all-drift", "/tmp/r"],
            &["--check-rust-nickel-drift", "/tmp/r"],
            &["--find-algo-equiv", "/tmp/r"],
            &["--find-semantic-drift", "/tmp/r"],
            &["--consolidate-algo-equiv", "/tmp/r"],
        ];
        for base_args in specialized {
            for flag in ["--baseline", "--save-baseline"] {
                let mut args = vec![flag, "/tmp/b.json"];
                args.extend_from_slice(base_args);
                let err = parse_err(&args);
                assert!(
                    err.contains(flag) && err.contains("default scan mode"),
                    "unexpected error for {args:?}: {err}"
                );
            }
        }
    }

    #[test]
    fn wave37_sarif_central_validation() {
        // Supported SARIF modes.
        for args in [
            &["--sarif", "/tmp/r"][..],
            &["--find-semantic-drift", "--sarif", "/tmp/r"][..],
            &["--find-algo-equiv", "--sarif", "/tmp/r"][..],
            &["--check-rust-nickel-drift", "--sarif", "/tmp/r"][..],
        ] {
            assert_eq!(parse(args).format, OutputFormat::Sarif);
        }

        // Rejected SARIF combinations.
        for args in [
            &["--sarif", "--extract", "/tmp/r"][..],
            &["--sarif", "--apply", "/tmp/r"][..],
            &["--sarif", "--extract-nickel", "w/s.ncl", "/tmp/r"][..],
            &["--sarif", "--extract-lean", "lean/S.lean", "/tmp/r"][..],
            &["--sarif", "--emit-lean-dumper", "/tmp/d.lean"][..],
            &["--sarif", "--apply-edits", "/tmp/e.json"][..],
            &["--sarif", "--build-fleet-index", "/tmp/idx.json", "/tmp/r"][..],
            &["--sarif", "--fleet-index", "/tmp/idx.json", "/tmp/r"][..],
            &["--sarif", "--emit-nickel-contracts", "/tmp/out", "/tmp/r"][..],
            &["--sarif", "--check-schema-drift", "/tmp/r"][..],
            &["--sarif", "--audit-arch", "/tmp/r"][..],
            &["--sarif", "--fix-all-drift", "/tmp/r"][..],
            &["--sarif", "--consolidate-algo-equiv", "/tmp/r"][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("--sarif cannot be combined with"),
                "unexpected error for {args:?}: {err}"
            );
        }
    }

    #[test]
    fn wave39_mneme_prev_state_decisions_and_emit_mneme_mode_validation() {
        // Supported `--mneme-prev-state`: default scan only.
        let scan_prev = parse(&[
            "--emit-mneme",
            "/tmp/cmd.json",
            "--mneme-prev-state",
            "/tmp/state.json",
            "/tmp/r",
        ]);
        assert_eq!(
            scan_prev.mneme_prev_state,
            Some(PathBuf::from("/tmp/state.json"))
        );
        for args in [
            &[
                "--find-semantic-drift",
                "--mneme-prev-state",
                "/tmp/s.json",
                "/tmp/r",
            ][..],
            &[
                "--audit-arch",
                "--mneme-prev-state",
                "/tmp/s.json",
                "/tmp/r",
            ][..],
            &[
                "--build-fleet-index",
                "/tmp/i.json",
                "--mneme-prev-state",
                "/tmp/s.json",
                "/tmp/r",
            ][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("--mneme-prev-state is only supported in default scan mode"),
                "unexpected error for {args:?}: {err}"
            );
        }

        // Supported `--mneme-decisions`.
        for args in [
            &["--mneme-decisions", "/tmp/d.json", "/tmp/r"][..],
            &[
                "--find-semantic-drift",
                "--mneme-decisions",
                "/tmp/d.json",
                "/tmp/r",
            ][..],
            &[
                "--check-rust-nickel-drift",
                "--mneme-decisions",
                "/tmp/d.json",
                "/tmp/r",
            ][..],
            &[
                "--fix-all-drift",
                "--mneme-decisions",
                "/tmp/d.json",
                "/tmp/r",
            ][..],
        ] {
            assert_eq!(
                parse(args).mneme_decisions,
                Some(PathBuf::from("/tmp/d.json"))
            );
        }

        // Rejected `--mneme-decisions`.
        for args in [
            &["--audit-arch", "--mneme-decisions", "/tmp/d.json", "/tmp/r"][..],
            &[
                "--find-algo-equiv",
                "--mneme-decisions",
                "/tmp/d.json",
                "/tmp/r",
            ][..],
            &[
                "--consolidate-algo-equiv",
                "--mneme-decisions",
                "/tmp/d.json",
                "/tmp/r",
            ][..],
            &[
                "--build-fleet-index",
                "/tmp/idx.json",
                "--mneme-decisions",
                "/tmp/d.json",
                "/tmp/r",
            ][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("--mneme-decisions is not supported with"),
                "unexpected error for {args:?}: {err}"
            );
        }

        // Supported `--emit-mneme` modes.
        for args in [
            &["--emit-mneme", "/tmp/m.json", "/tmp/r"][..],
            &["--find-algo-equiv", "--emit-mneme", "/tmp/m.json", "/tmp/r"][..],
            &[
                "--find-semantic-drift",
                "--emit-mneme",
                "/tmp/m.json",
                "/tmp/r",
            ][..],
            &[
                "--check-rust-nickel-drift",
                "--emit-mneme",
                "/tmp/m.json",
                "/tmp/r",
            ][..],
            &["--fix-all-drift", "--emit-mneme", "/tmp/m.json", "/tmp/r"][..],
            &[
                "--consolidate-algo-equiv",
                "--emit-mneme",
                "/tmp/m.json",
                "/tmp/r",
            ][..],
            &[
                "--build-fleet-index",
                "/tmp/idx.json",
                "--emit-mneme",
                "/tmp/m.json",
                "/tmp/r",
            ][..],
        ] {
            assert_eq!(parse(args).emit_mneme, Some(PathBuf::from("/tmp/m.json")));
        }

        // Rejected `--emit-mneme` modes.
        for args in [
            &["--audit-arch", "--emit-mneme", "/tmp/m.json", "/tmp/r"][..],
            &[
                "--check-schema-drift",
                "--emit-mneme",
                "/tmp/m.json",
                "/tmp/r",
            ][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("--emit-mneme is not supported with"),
                "unexpected error for {args:?}: {err}"
            );
        }

        // Supported `--emit-mneme-miner` modes.
        for args in [
            &["--emit-mneme-miner", "/tmp/mp.json", "/tmp/r"][..],
            &[
                "--find-algo-equiv",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
            &[
                "--find-semantic-drift",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
            &[
                "--check-rust-nickel-drift",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
            &[
                "--fix-all-drift",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
            &[
                "--consolidate-algo-equiv",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
            &[
                "--build-fleet-index",
                "/tmp/fi.json",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
        ] {
            assert_eq!(
                parse(args).emit_mneme_miner,
                Some(PathBuf::from("/tmp/mp.json"))
            );
        }

        // Rejected `--emit-mneme-miner` modes.
        for args in [
            &[
                "--audit-arch",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
            &[
                "--check-schema-drift",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
            &[
                "--emit-lean-dumper",
                "/tmp/d.lean",
                "--emit-mneme-miner",
                "/tmp/mp.json",
                "/tmp/r",
            ][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("--emit-mneme-miner is not supported with"),
                "unexpected error for {args:?}: {err}"
            );
        }
    }

    #[test]
    fn fixpoint_and_max_passes_flags_parse_and_validate_fail_closed() {
        let default_fp = parse(&["--extract", "--apply", "--fixpoint", "/tmp/r"]);
        assert_eq!(
            default_fp.fixpoint,
            FixpointMode::Enabled { max_passes: 16 }
        );
        assert_eq!(default_fp.extract_mode, ExtractMode::Apply);

        let custom_fp = parse(&[
            "--extract",
            "--apply",
            "--fixpoint",
            "--max-passes",
            "5",
            "/tmp/r",
        ]);
        assert_eq!(custom_fp.fixpoint, FixpointMode::Enabled { max_passes: 5 });

        let apply_only_fp = parse(&["--apply", "--fixpoint", "/tmp/r"]);
        assert_eq!(
            apply_only_fp.fixpoint,
            FixpointMode::Enabled { max_passes: 16 }
        );
        assert_eq!(apply_only_fp.extract_mode, ExtractMode::Apply);

        let off_fp = parse(&["--extract", "--apply", "/tmp/r"]);
        assert_eq!(off_fp.fixpoint, FixpointMode::Off);

        // `--fixpoint` without `--apply` fails closed.
        for args in [
            &["--extract", "--fixpoint", "/tmp/r"][..],
            &["--fixpoint", "/tmp/r"][..],
        ] {
            let err = parse_err(args);
            assert!(
                err.contains("--fixpoint requires --apply"),
                "unexpected error for {args:?}: {err}"
            );
        }

        // `--max-passes 0` fails closed.
        let zero_err = parse_err(&[
            "--extract",
            "--apply",
            "--fixpoint",
            "--max-passes",
            "0",
            "/tmp/r",
        ]);
        assert!(
            zero_err.contains("0") && zero_err.contains("1.."),
            "unexpected error for --max-passes 0: {zero_err}"
        );

        // `--max-passes` without `--fixpoint` fails closed.
        let req_err = parse_err(&["--extract", "--apply", "--max-passes", "4", "/tmp/r"]);
        assert!(
            req_err.contains("--fixpoint"),
            "unexpected error for --max-passes without --fixpoint: {req_err}"
        );

        // `--fixpoint` cannot be combined with specialized modes.
        let mode_err = parse_err(&["--fix-all-drift", "--apply", "--fixpoint", "/tmp/r"]);
        assert!(
            mode_err.contains("--fixpoint cannot be combined with --fix-all-drift"),
            "unexpected error: {mode_err}"
        );
    }
}
