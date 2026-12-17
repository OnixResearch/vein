//! Property tests for `vein-core` invariants:
//!
//! 1. Parsing, normalization, and scoring never panic, on arbitrary text or on
//!    generated Rust with Unicode, BOMs, comments, macros, and nested blocks.
//! 2. A report is a pure function of the *set* of ingested files: every ingestion
//!    order produces byte-identical JSON.
//! 3. Every auto-extraction action edits valid byte ranges that do not overlap, and
//!    every file it rewrites still parses.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

use proptest::prelude::*;
use proptest::sample::subsequence;
use proptest::test_runner::{Config as RunnerConfig, TestRunner};
use vein_core::Analyzer;
use vein_core::extract::{
    AutoParameterize, CrossCrateExtraction, ExtractConfig, ExtractionActionKind, FileEdit,
    FileEditKind, MethodExtraction, PrivateInlinePolicy, SemanticInferencePolicy, SourceKey,
    apply_file_edits, plan_extractions,
};
use vein_core::index::{AnalysisConfig, BlockDetectionPolicy, CrossRepoPolicy};
use vein_core::octet_api::{
    OctetSeamCheckConfig, check_candidate_against_corpus, check_sources_for_seams,
};

const BOM: &str = "\u{feff}";

/// Identifiers mixing ASCII and Unicode XID letters; any four are pairwise distinct.
const IDENTS: &[&str] = &[
    "x",
    "data",
    "raw_bytes",
    "ñame",
    "δata",
    "input",
    "buf",
    "zähler",
];

fn small_config() -> AnalysisConfig {
    AnalysisConfig {
        min_fn_tokens: 15,
        min_file_tokens: 60,
        min_shared_shingles: 4,
        cross_repo: CrossRepoPolicy::IncludeSameRepo,
        ..AnalysisConfig::default()
    }
}

// ---------------------------------------------------------------------------
// 1. No-panic fuzzing
// ---------------------------------------------------------------------------

fn leaf_stmt() -> impl Strategy<Value = String> {
    prop_oneof![
        (0usize..IDENTS.len(), "\\PC{0,12}")
            .prop_map(|(i, text)| format!("let {} = {:?};", IDENTS[i], text)),
        "\\PC{0,16}".prop_map(|text| format!("println!(\"{{}}\", {text:?});")),
        Just("let v = vec![1u8, 2, 3].iter().map(|b| b * 2).sum::<u8>();".to_owned()),
        Just("// ünïcödé comment ✓".to_owned()),
        Just("/* outer /* nested */ comment */".to_owned()),
        Just("my_macro! { weird tokens => $x:tt ; [ ] }".to_owned()),
        Just("match 3 { 0 => {}, n if n > 1 => { let _ = n; }, _ => (), }".to_owned()),
        Just("let r = r#\"raw \"string\" ✓\"#;".to_owned()),
        (0u32..1000).prop_map(|n| format!("let _ = {n}u32.wrapping_mul({n});")),
    ]
}

fn block_body() -> impl Strategy<Value = String> {
    leaf_stmt().prop_recursive(4, 32, 4, |inner| {
        prop::collection::vec(inner, 0..4).prop_flat_map(|stmts| {
            let body = stmts.join("\n");
            prop_oneof![
                Just(format!("{{\n{body}\n}}")),
                Just(format!("if true {{\n{body}\n}} else {{ {{ }} }}")),
                Just(format!("loop {{\n{body}\nbreak;\n}}")),
                Just(format!("let _c = || {{\n{body}\n}};")),
            ]
        })
    })
}

fn generated_rust_file() -> impl Strategy<Value = String> {
    let item = (
        0usize..IDENTS.len(),
        prop::collection::vec(block_body(), 0..4),
        prop_oneof![
            Just(""),
            Just("#[inline]\n"),
            Just("/// Döc ✓\n"),
            Just("#[cfg(test)]\n")
        ],
    )
        .prop_map(|(name, stmts, attr)| {
            format!(
                "{attr}pub fn f_{}(a: u8) -> u8 {{\n{}\na\n}}\n",
                IDENTS[name],
                stmts.join("\n")
            )
        });
    (
        any::<bool>(),
        prop::collection::vec(item, 1..4),
        prop::option::of(any::<prop::sample::Index>()),
    )
        .prop_map(|(bom, items, cut)| {
            let mut src = format!(
                "{}//! Generated ✓\n{}",
                if bom { BOM } else { "" },
                items.join("\n")
            );
            if let Some(cut) = cut {
                // Truncate at a char boundary to produce unparsable input too.
                let boundaries: Vec<usize> = src.char_indices().map(|(i, _)| i).collect();
                src.truncate(boundaries[cut.index(boundaries.len())]);
            }
            src
        })
}

fn ingest_all_never_panics(sources: &[String]) -> Result<(), TestCaseError> {
    let mut analyzer = Analyzer::new(small_config());
    let triples: Vec<(String, String, String)> = sources
        .iter()
        .enumerate()
        .map(|(i, s)| (format!("repo{}", i % 2), format!("src/f{i}.rs"), s.clone()))
        .collect();
    for (repo, path, src) in &triples {
        analyzer.ingest_source(repo, path, src);
    }
    let report = analyzer.finish();
    prop_assert_eq!(
        report.files_indexed + report.files_skipped_parse_error,
        sources.len()
    );

    let config = OctetSeamCheckConfig {
        analysis: small_config(),
        ..OctetSeamCheckConfig::default()
    };
    let _ = check_sources_for_seams(&triples, &config);
    if let Some((repo, path, src)) = triples.first() {
        let diags = check_candidate_against_corpus(repo, path, src, &triples, &config);
        prop_assert!(diags.iter().all(|d| &d.repo == repo && &d.path == path));
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 96, ..ProptestConfig::default() })]

    #[test]
    fn arbitrary_text_never_panics(
        a in any::<String>(),
        b in "\\PC{0,300}",
        c in "[{}()\\[\\];:,.<>#!&'\"a-z0-9 \n\u{feff}]{0,200}",
    ) {
        ingest_all_never_panics(&[a, b, c])?;
    }

    #[test]
    fn generated_rust_never_panics(files in prop::collection::vec(generated_rust_file(), 1..4)) {
        ingest_all_never_panics(&files)?;
    }

    #[test]
    fn arbitrary_text_never_panics_in_lean_frontend(
        a in any::<String>(),
        b in "[a-zA-Z0-9_ \n\t:=/\\-\\|\\(\\)\\{\\}\\[\\]⟨⟩«»'\"@#λ∀∃→←≤≥≠∧∨·]{0,300}",
    ) {
        let mut an = Analyzer::new(small_config());
        an.ingest_source_for_language(vein_core::SourceLanguage::Lean, "r0", "A.lean", &a);
        an.ingest_source_for_language(vein_core::SourceLanguage::Lean, "r1", "B.lean", &b);
        let report = an.finish();
        prop_assert_eq!(report.files_indexed, 2);
        prop_assert_eq!(report.files_skipped_parse_error, 0);
    }
}

// ---------------------------------------------------------------------------
// 2. Order independence
// ---------------------------------------------------------------------------

/// Function `k` of a family; `variant` renames bindings (1) or adds a statement (2).
fn family_fn(file: usize, k: usize, variant: usize) -> String {
    let (acc, item, src) = match variant {
        0 => ("acc", "v", "input"),
        1 => ("total", "x", "data"),
        _ => ("ѕum", "it", "xs"),
    };
    let extra = if variant == 2 {
        format!("    let _ = {src}.len();\n")
    } else {
        String::new()
    };
    format!(
        "pub fn fam{k}_f{file}({src}: &[u32], bias: u32) -> u32 {{\n\
         \x20   let mut {acc} = bias;\n\
         \x20   for {item} in {src}.iter() {{\n\
         \x20       {acc} = {acc}.fold_{k}(*{item});\n\
         \x20       {acc} = {acc}.step_{k}({acc} >> 1, *{item});\n\
         \x20       {acc} = {acc}.mix_{k}({acc} << 2, *{item});\n\
         \x20   }}\n\
         {extra}\
         \x20   {acc}\n\
         }}\n"
    )
}

#[derive(Debug, Clone)]
struct CorpusFile {
    repo: usize,
    fns: Vec<(usize, usize)>,
}

fn corpus_strategy() -> impl Strategy<Value = (Vec<CorpusFile>, Vec<usize>)> {
    let file = (
        0usize..3,
        prop::collection::vec((0usize..4, 0usize..3), 1..4),
    )
        .prop_map(|(repo, fns)| CorpusFile { repo, fns });
    prop::collection::vec(file, 3..7).prop_flat_map(|files| {
        let order: Vec<usize> = (0..files.len()).collect();
        (Just(files), Just(order).prop_shuffle())
    })
}

fn corpus_triples(files: &[CorpusFile]) -> Vec<(String, String, String)> {
    files
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let src: String = f.fns.iter().map(|&(k, v)| family_fn(i, k, v)).collect();
            (format!("repo-{}", f.repo), format!("src/file{i}.rs"), src)
        })
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 64, ..ProptestConfig::default() })]

    #[test]
    fn report_json_is_independent_of_ingestion_order(
        (files, order) in corpus_strategy(),
        use_lsh in any::<bool>(),
        blocks in any::<bool>(),
        same_repo in any::<bool>(),
    ) {
        let config = AnalysisConfig {
            min_fn_tokens: 20,
            min_shared_shingles: 5,
            lsh_threshold_units: if use_lsh { 2 } else { 256 },
            block_detection: if blocks {
                BlockDetectionPolicy::Enabled { min_block_tokens: 12 }
            } else {
                BlockDetectionPolicy::Disabled
            },
            cross_repo: if same_repo { CrossRepoPolicy::IncludeSameRepo } else { CrossRepoPolicy::CrossRepoOnly },
            ..AnalysisConfig::default()
        };
        let triples = corpus_triples(&files);
        let run = |indices: &mut dyn Iterator<Item = usize>| {
            let mut analyzer = Analyzer::new(config.clone());
            for i in indices {
                let (repo, path, src) = &triples[i];
                analyzer.ingest_source(repo, path, src);
            }
            serde_json::to_string(&analyzer.finish()).map_err(|e| TestCaseError::fail(e.to_string()))
        };
        let forward = run(&mut (0..triples.len()))?;
        let shuffled = run(&mut order.iter().copied())?;
        let reversed = run(&mut (0..triples.len()).rev())?;
        prop_assert_eq!(&forward, &shuffled);
        prop_assert_eq!(&forward, &reversed);

        // The octet API inherits the same guarantee.
        let lint = OctetSeamCheckConfig { analysis: config.clone(), ..OctetSeamCheckConfig::default() };
        let permuted: Vec<_> = order.iter().map(|&i| triples[i].clone()).collect();
        prop_assert_eq!(check_sources_for_seams(&triples, &lint), check_sources_for_seams(&permuted, &lint));
        let (repo, path, src) = &triples[0];
        prop_assert_eq!(
            check_candidate_against_corpus(repo, path, src, &triples, &lint),
            check_candidate_against_corpus(repo, path, src, &permuted, &lint)
        );
    }
}

// ---------------------------------------------------------------------------
// 3. Extraction syntactic soundness
// ---------------------------------------------------------------------------

const ATTRS: &[&str] = &[
    "",
    "#[inline]\n",
    "#[must_use]\n",
    "/// Döcumented ✓.\n",
    "#[allow(dead_code)]\n#[inline]\n",
];

const RETURNS: &[&str] = &[
    "{acc}",
    "{acc}.wrapping_add({p}.len() as u32)",
    "{acc} ^ {q}",
    "if {acc} > {q} {{ {acc} }} else {{ {q} }}",
];

/// How the duplicate differs from the canonical function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Divergence {
    Exact,
    Literal,
    Near,
}

#[derive(Debug, Clone)]
struct DupCase {
    bom: bool,
    module_doc: bool,
    attrs: (usize, usize),
    names: (Vec<&'static str>, Vec<&'static str>),
    ret: usize,
    divergence: Divergence,
    lit: u32,
    private_dup: bool,
    caller: bool,
    methods: bool,
    cross_file: bool,
    extract: (bool, bool, bool, bool),
}

struct FnSpec<'a> {
    attrs: &'a str,
    vis: &'a str,
    name: &'a str,
    names: &'a [&'static str],
    ret: usize,
    lit: u32,
    extra: bool,
}

fn dup_fn(spec: &FnSpec<'_>) -> String {
    let [p, q, acc, item] = [spec.names[0], spec.names[1], spec.names[2], spec.names[3]];
    let ret = RETURNS[spec.ret]
        .replace("{acc}", acc)
        .replace("{p}", p)
        .replace("{q}", q)
        .replace("{{", "{")
        .replace("}}", "}");
    let extra = if spec.extra {
        format!("    let _ = {p}.is_empty();\n")
    } else {
        String::new()
    };
    format!(
        "{attrs}{vis}fn {name}({p}: &[u32], {q}: u32) -> u32 {{\n\
         \x20   let mut {acc} = {q};\n\
         \x20   for {item} in {p}.iter() {{\n\
         \x20       {acc} = {acc}.wrapping_mul({lit}).wrapping_add(*{item});\n\
         \x20       if {acc} > 1000 {{\n\
         \x20           {acc} ^= {item}.rotate_left(3);\n\
         \x20       }}\n\
         \x20   }}\n\
         {extra}\
         \x20   {ret}\n\
         }}\n",
        attrs = spec.attrs,
        vis = spec.vis,
        name = spec.name,
        lit = spec.lit,
    )
}

fn method_pair(a: &[&str], b: &[&str]) -> String {
    let method = |name: &str, n: &[&str]| {
        format!(
            "    pub fn {name}(&self, {p}: &[u32]) -> u32 {{\n\
             \x20       let mut {acc} = self.seed;\n\
             \x20       for {item} in {p} {{\n\
             \x20           {acc} = {acc}.wrapping_add(*{item}).rotate_left(5);\n\
             \x20       }}\n\
             \x20       {acc}\n\
             \x20   }}\n",
            p = n[0],
            acc = n[2],
            item = n[3],
        )
    };
    format!(
        "pub struct Acc {{\n    seed: u32,\n}}\n\nimpl Acc {{\n{}\n{}}}\n",
        method("fold_a", a),
        method("fold_b", b)
    )
}

impl DupCase {
    fn sources(&self) -> BTreeMap<SourceKey, String> {
        let canonical = FnSpec {
            attrs: ATTRS[self.attrs.0],
            vis: "pub ",
            name: "canon_sum",
            names: &self.names.0,
            ret: self.ret,
            lit: self.lit,
            extra: false,
        };
        let duplicate = FnSpec {
            attrs: ATTRS[self.attrs.1],
            vis: if self.private_dup { "" } else { "pub " },
            name: "dup_sum",
            names: &self.names.1,
            ret: self.ret,
            lit: if self.divergence == Divergence::Literal {
                self.lit + 1
            } else {
                self.lit
            },
            extra: self.divergence == Divergence::Near,
        };
        let mut lib = String::new();
        if self.bom {
            lib.push_str(BOM);
        }
        if self.module_doc {
            lib.push_str("//! Generated crate root ✓.\n\n");
        }
        if self.cross_file {
            lib.push_str("pub mod other;\n\n");
        }
        lib.push_str(&dup_fn(&canonical));
        lib.push('\n');
        lib.push_str(&dup_fn(&duplicate));
        if self.caller {
            lib.push_str(
                "\npub fn call_dup() -> u32 {\n    dup_sum(&[1, 2, 3], 4) + dup_sum(&[], 0)\n}\n",
            );
        }
        if self.methods {
            lib.push('\n');
            lib.push_str(&method_pair(&self.names.0, &self.names.1));
        }
        let mut sources = BTreeMap::new();
        sources.insert(("repo".to_owned(), "src/lib.rs".to_owned()), lib);
        if self.cross_file {
            let other = FnSpec {
                attrs: "",
                vis: "pub ",
                name: "other_sum",
                names: &self.names.1,
                ret: self.ret,
                lit: self.lit,
                extra: false,
            };
            sources.insert(
                ("repo".to_owned(), "src/other.rs".to_owned()),
                dup_fn(&other),
            );
        }
        sources
    }

    fn extract_config(&self) -> ExtractConfig {
        let (extract_to, parameterize, methods, inline) = self.extract;
        ExtractConfig {
            extract_to: extract_to.then(|| "src/vein_shared.rs".to_owned()),
            auto_parameterize: if parameterize {
                AutoParameterize::Enabled { max_params: 3 }
            } else {
                AutoParameterize::Disabled
            },
            method_extraction: if methods {
                MethodExtraction::SameImplDelegate
            } else {
                MethodExtraction::Disabled
            },
            inline_private: if inline {
                PrivateInlinePolicy::InlineCrossFilePrivate
            } else {
                PrivateInlinePolicy::KeepWrappers
            },
            cross_crate: CrossCrateExtraction::Disabled,
            ..ExtractConfig::default()
        }
    }
}

fn names_strategy() -> impl Strategy<Value = Vec<&'static str>> {
    subsequence(IDENTS, 4).prop_shuffle()
}

fn dup_case_strategy() -> impl Strategy<Value = DupCase> {
    (
        (
            any::<bool>(),
            any::<bool>(),
            (0..ATTRS.len(), 0..ATTRS.len()),
        ),
        (names_strategy(), names_strategy()),
        (
            0..RETURNS.len(),
            prop_oneof![
                3 => Just(Divergence::Exact),
                1 => Just(Divergence::Literal),
                1 => Just(Divergence::Near),
            ],
            2u32..100,
        ),
        (any::<bool>(), any::<bool>(), any::<bool>(), any::<bool>()),
        (any::<bool>(), any::<bool>(), any::<bool>(), any::<bool>()),
    )
        .prop_map(
            |(
                (bom, module_doc, attrs),
                names,
                (ret, divergence, lit),
                (private_dup, caller, methods, cross_file),
                extract,
            )| DupCase {
                bom,
                module_doc,
                attrs,
                names,
                ret,
                divergence,
                lit,
                private_dup,
                caller,
                methods,
                cross_file,
                extract,
            },
        )
}

/// Check one group of edits against the original sources; returns rewritten files.
fn check_edits(
    edits: &[&FileEdit],
    sources: &BTreeMap<SourceKey, String>,
) -> Result<Vec<(SourceKey, String)>, String> {
    let mut by_file: BTreeMap<SourceKey, Vec<&FileEdit>> = BTreeMap::new();
    for edit in edits {
        by_file
            .entry((edit.repo.clone(), edit.path.clone()))
            .or_default()
            .push(edit);
    }
    let mut rewritten = Vec::new();
    for (key, file_edits) in by_file {
        let original = sources.get(&key).map(String::as_str);
        let text = original.unwrap_or("");
        let mut spans: Vec<(usize, usize)> = Vec::new();
        for edit in file_edits
            .iter()
            .filter(|e| e.kind == FileEditKind::ReplaceSpan)
        {
            if edit.start_byte > edit.end_byte
                || edit.end_byte > text.len()
                || !text.is_char_boundary(edit.start_byte)
                || !text.is_char_boundary(edit.end_byte)
            {
                return Err(format!(
                    "invalid span {}..{} in {:?} (len {})",
                    edit.start_byte,
                    edit.end_byte,
                    key,
                    text.len()
                ));
            }
            spans.push((edit.start_byte, edit.end_byte));
        }
        spans.sort_unstable();
        if let Some(pair) = spans.windows(2).find(|w| w[0].1 > w[1].0) {
            return Err(format!(
                "overlapping spans {:?} and {:?} in {key:?}",
                pair[0], pair[1]
            ));
        }
        let output = apply_file_edits(original, &file_edits)?;
        syn::parse_file(&output)
            .map_err(|e| format!("rewritten {key:?} does not parse: {e}\n{output}"))?;
        rewritten.push((key, output));
    }
    Ok(rewritten)
}

fn check_case(case: &DupCase, kinds_seen: &RefCell<BTreeSet<String>>) -> Result<usize, String> {
    let sources = case.sources();
    for (key, src) in &sources {
        syn::parse_file(src)
            .map_err(|e| format!("generator emitted invalid Rust in {key:?}: {e}"))?;
    }
    let mut analyzer = Analyzer::new(small_config());
    for ((repo, path), src) in &sources {
        analyzer.ingest_source(repo, path, src);
    }
    let report = analyzer.finish();
    let plan = plan_extractions(&report, &sources, &case.extract_config());
    for action in &plan.actions {
        let edits: Vec<&FileEdit> = action.edits.iter().collect();
        check_edits(&edits, &sources)
            .map_err(|e| format!("action {} ({:?}): {e}", action.id, action.kind))?;
        kinds_seen.borrow_mut().insert(format!("{:?}", action.kind));
    }
    Ok(plan.actions.len())
}

#[test]
fn extraction_actions_are_byte_valid_non_overlapping_and_parse() {
    let mut runner = TestRunner::new(RunnerConfig {
        cases: 160,
        ..RunnerConfig::default()
    });
    let actions = Cell::new(0usize);
    let kinds_seen = RefCell::new(BTreeSet::new());
    let result = runner.run(&dup_case_strategy(), |case| {
        let n = check_case(&case, &kinds_seen).map_err(TestCaseError::fail)?;
        actions.set(actions.get() + n);
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    // The property must not hold vacuously: generated clones do get auto-extracted.
    assert!(
        actions.get() > 0,
        "no auto-extraction actions were generated"
    );
    assert!(
        kinds_seen
            .borrow()
            .contains(&format!("{:?}", ExtractionActionKind::SameFileDelegate)),
        "{:?}",
        kinds_seen.borrow()
    );
}

#[test]
fn base_duplicate_case_extracts_with_bom_and_unicode_names() {
    let case = DupCase {
        bom: true,
        module_doc: true,
        // Doc comments may differ; other attributes must match for auto-extraction.
        attrs: (3, 0),
        names: (
            vec!["ñame", "q", "δata", "it"],
            vec!["x", "zähler", "acc", "v"],
        ),
        ret: 1,
        divergence: Divergence::Exact,
        lit: 7,
        private_dup: false,
        caller: false,
        methods: false,
        cross_file: false,
        extract: (false, false, false, false),
    };
    let kinds = RefCell::new(BTreeSet::new());
    assert_eq!(check_case(&case, &kinds), Ok(1));
}

// ---------------------------------------------------------------------------
// 4. Two-pass extraction idempotency
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct IdempotencyCase {
    names: (Vec<&'static str>, Vec<&'static str>),
    ret: usize,
    literal_divergent: bool,
    lit: u32,
    cross_file: bool,
    three_way: bool,
}

fn idempotent_dup_fn(
    name: &str,
    names: &[&'static str],
    ret: usize,
    lit: u32,
) -> String {
    let [p, q, acc, item] = [names[0], names[1], names[2], names[3]];
    let ret_expr = RETURNS[ret]
        .replace("{acc}", acc)
        .replace("{p}", p)
        .replace("{q}", q)
        .replace("{{", "{")
        .replace("}}", "}");
    format!(
        "pub fn {name}({p}: &[u32], {q}: u32) -> u32 {{\n\
         \x20   let mut {acc} = {q};\n\
         \x20   for {item} in {p}.iter() {{\n\
         \x20       {acc} = {acc}.wrapping_mul({lit}u32).wrapping_add(*{item});\n\
         \x20       if {acc} > 1000u32 {{\n\
         \x20           {acc} ^= {item}.rotate_left(3);\n\
         \x20       }}\n\
         \x20   }}\n\
         \x20   {ret_expr}\n\
         }}\n"
    )
}

fn idempotency_case_strategy() -> impl Strategy<Value = IdempotencyCase> {
    (
        (names_strategy(), names_strategy()),
        0..RETURNS.len(),
        any::<bool>(),
        2u32..100,
        any::<bool>(),
        any::<bool>(),
    )
        .prop_map(
            |(names, ret, literal_divergent, lit, cross_file, three_way)| IdempotencyCase {
                names,
                ret,
                literal_divergent,
                lit,
                cross_file,
                three_way,
            },
        )
}

fn apply_plan_to_sources(
    sources: &BTreeMap<SourceKey, String>,
    actions: &[vein_core::extract::ExtractionAction],
) -> Result<BTreeMap<SourceKey, String>, String> {
    let mut by_file: BTreeMap<SourceKey, Vec<&FileEdit>> = BTreeMap::new();
    for edit in actions.iter().flat_map(|a| a.edits.iter()) {
        by_file
            .entry((edit.repo.clone(), edit.path.clone()))
            .or_default()
            .push(edit);
    }
    let mut next = sources.clone();
    for (key, file_edits) in by_file {
        let original = sources.get(&key).map(String::as_str);
        let updated = apply_file_edits(original, &file_edits)?;
        syn::parse_file(&updated)
            .map_err(|e| format!("pass-1 rewritten {key:?} does not parse: {e}\n{updated}"))?;
        next.insert(key, updated);
    }
    Ok(next)
}

fn run_idempotency_case(case: &IdempotencyCase) -> Result<usize, String> {
    let dup_lit = if case.literal_divergent {
        case.lit + 1
    } else {
        case.lit
    };
    let mut sources = BTreeMap::new();
    if case.cross_file {
        let mut lib = String::from("pub mod a;\npub mod b;\n");
        if case.three_way && !case.literal_divergent {
            lib.push_str("pub mod c;\n");
        }
        sources.insert(("repo".to_owned(), "src/lib.rs".to_owned()), lib);
        sources.insert(
            ("repo".to_owned(), "src/a.rs".to_owned()),
            idempotent_dup_fn("calc_a", &case.names.0, case.ret, case.lit),
        );
        sources.insert(
            ("repo".to_owned(), "src/b.rs".to_owned()),
            idempotent_dup_fn("calc_b", &case.names.1, case.ret, dup_lit),
        );
        if case.three_way && !case.literal_divergent {
            sources.insert(
                ("repo".to_owned(), "src/c.rs".to_owned()),
                idempotent_dup_fn("calc_c", &case.names.0, case.ret, case.lit),
            );
        }
    } else {
        let mut lib = idempotent_dup_fn("calc_a", &case.names.0, case.ret, case.lit);
        lib.push('\n');
        lib.push_str(&idempotent_dup_fn(
            "calc_b",
            &case.names.1,
            case.ret,
            dup_lit,
        ));
        if case.three_way && !case.literal_divergent {
            lib.push('\n');
            lib.push_str(&idempotent_dup_fn(
                "calc_c",
                &case.names.0,
                case.ret,
                case.lit,
            ));
        }
        sources.insert(("repo".to_owned(), "src/lib.rs".to_owned()), lib);
    }

    // Low token threshold ensures delegating wrappers emitted in Pass 1 are still
    // indexed and matched on Pass 2, actively exercising the terminal-wrapper guard.
    let analysis_cfg = AnalysisConfig {
        min_fn_tokens: 8,
        min_file_tokens: 60,
        min_shared_shingles: 2,
        cross_repo: CrossRepoPolicy::IncludeSameRepo,
        ..AnalysisConfig::default()
    };
    let extract_cfg = ExtractConfig {
        extract_to: case.cross_file.then(|| "src/vein_shared.rs".to_owned()),
        auto_parameterize: AutoParameterize::Enabled { max_params: 3 },
        semantic_inference: SemanticInferencePolicy::Enabled,
        ..ExtractConfig::default()
    };

    let analyze = |srcs: &BTreeMap<SourceKey, String>| {
        let mut an = Analyzer::new(analysis_cfg.clone());
        for ((repo, path), src) in srcs {
            an.ingest_source(repo, path, src);
        }
        let report = an.finish();
        plan_extractions(&report, srcs, &extract_cfg)
    };

    let pass1 = analyze(&sources);
    if pass1.actions.is_empty() {
        return Err(format!(
            "expected Pass 1 to extract duplicates, got 0 actions (manual={:?})",
            pass1.manual_plans
        ));
    }
    let after_pass1 = apply_plan_to_sources(&sources, &pass1.actions)?;
    let pass2 = analyze(&after_pass1);
    if !pass2.actions.is_empty() {
        return Err(format!(
            "expected 0 actions on Pass 2 (2-pass idempotency), got {} action(s):\n{:#?}\nsources after pass 1:\n{:#?}",
            pass2.actions.len(),
            pass2.actions,
            after_pass1
        ));
    }
    Ok(pass1.actions.len())
}

#[test]
fn two_pass_extraction_is_idempotent_for_exact_and_literal_divergent_clones() {
    let mut runner = TestRunner::new(RunnerConfig {
        cases: 96,
        ..RunnerConfig::default()
    });
    let total_pass1_actions = Cell::new(0usize);
    let result = runner.run(&idempotency_case_strategy(), |case| {
        let n = run_idempotency_case(&case).map_err(TestCaseError::fail)?;
        total_pass1_actions.set(total_pass1_actions.get() + n);
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    assert!(
        total_pass1_actions.get() >= 96,
        "expected every generated case to perform Pass-1 extraction"
    );
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 64, ..ProptestConfig::default() })]

    #[test]
    fn nssa_c_go_frontends_are_total_and_deterministic_on_arbitrary_input(src in ".*") {
        for lang in [
            vein_core::SourceLanguage::Nssa,
            vein_core::SourceLanguage::C,
            vein_core::SourceLanguage::Go,
        ] {
            let cfg = AnalysisConfig {
                min_fn_tokens: 1,
                min_file_tokens: 1,
                block_detection: BlockDetectionPolicy::Enabled { min_block_tokens: 1 },
                ..AnalysisConfig::default()
            };
            let an = Analyzer::new(cfg);
            let a = an.extract_source_for_language(lang, &src);
            let b = an.extract_source_for_language(lang, &src);
            prop_assert!(a.is_some());
            let ja = serde_json::to_string(&a).map_err(|e| TestCaseError::fail(e.to_string()))?;
            let jb = serde_json::to_string(&b).map_err(|e| TestCaseError::fail(e.to_string()))?;
            prop_assert_eq!(ja, jb);
            let schemas_a = vein_core::schema_drift::extract_schemas(lang, "r", "f", &src);
            let schemas_b = vein_core::schema_drift::extract_schemas(lang, "r", "f", &src);
            prop_assert_eq!(schemas_a, schemas_b);
        }
        // Triple-kernel root extraction is total & deterministic too.
        let r1 = vein_core::triple_kernel::extract_lean_export_roots(&src);
        let r2 = vein_core::triple_kernel::extract_lean_export_roots(&src);
        prop_assert_eq!(r1, r2);
    }
}
