//! End-to-end Wave 4–6 CLI tests: multi-language scanning (`--lang`) and the Wave 5
//! extraction policies (`--semantic`, `--extract-blocks`, `--extract-traits`,
//! `--parameterize-closures`) applied and verified with a real `cargo check`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::Value;

const MINIMAL_CARGO_TOML: &str = r#"[package]
name = "vein-fixture"
version = "0.1.0"
edition = "2024"
"#;

struct TempRoot(PathBuf);

impl TempRoot {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "vein-cli-w46-{label}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_file(path: &Path, content: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, content).unwrap();
}

fn run_vein(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("--no-cache")
        .args(args)
        .output()
        .unwrap()
}

fn run_vein_json(args: &[&str]) -> Value {
    let output = run_vein(&[&["--json"], args].concat());
    assert!(
        output.status.success(),
        "vein failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

/// A one-file crate holding `lib_rs`.
fn fixture_crate(root: &TempRoot, lib_rs: &str) -> PathBuf {
    let crate_dir = root.0.join("fixture");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    write_file(&crate_dir.join("src/lib.rs"), lib_rs);
    crate_dir
}

fn action_kinds(doc: &Value) -> Vec<String> {
    let mut kinds: Vec<String> = doc["plan"]["actions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["kind"].as_str().unwrap().to_owned())
        .collect();
    kinds.sort();
    kinds
}

/// Plan with `detect` (the clone is found but stays a Tier 2 plan), then with `enable`
/// (dry-run plans `expected_kinds`), then apply `enable` under real `cargo check`.
/// Returns the rewritten `src/lib.rs`.
fn assert_flag_enables_verified_extraction(
    lib_rs: &str,
    detect: &[&str],
    enable: &[&str],
    min_tokens: &str,
    expected_kinds: &[&str],
) -> String {
    let root = TempRoot::new("apply");
    let crate_dir = fixture_crate(&root, lib_rs);
    let crate_str = crate_dir.to_str().unwrap();
    let base = ["--extract", "--allow-additive", "--min-tokens", min_tokens];

    let without = run_vein_json(&[&base[..], detect, &[crate_str]].concat());
    assert!(action_kinds(&without).is_empty(), "{without}");
    assert!(
        !without["plan"]["manual_plans"]
            .as_array()
            .unwrap()
            .is_empty(),
        "{without}"
    );

    let dry = run_vein_json(&[&base[..], enable, &[crate_str]].concat());
    assert_eq!(action_kinds(&dry), expected_kinds, "{dry}");
    assert_eq!(dry["mode"], "dry-run");

    let applied = run_vein_json(&[&base[..], enable, &["--apply", "--verify", crate_str]].concat());
    let outcomes = applied["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), expected_kinds.len(), "{applied}");
    assert!(
        outcomes
            .iter()
            .all(|o| o["status"] == "applied" && o["verified"] == true),
        "{applied}"
    );
    let rewritten = fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap();
    assert_ne!(rewritten, lib_rs);
    rewritten
}

const MIXED_RUST: &str = r#"pub fn score_alpha(input: &[u8], salt: usize) -> usize {
    let mut acc = salt;
    for b in input {
        acc = acc.wrapping_mul(31).wrapping_add(*b as usize);
    }
    acc ^ (acc >> 7)
}

pub fn score_beta(bytes: &[u8], seed: usize) -> usize {
    let mut total = seed;
    for byte in bytes {
        total = total.wrapping_mul(31).wrapping_add(*byte as usize);
    }
    total ^ (total >> 7)
}
"#;

const MIXED_PYTHON: &str = r#"def weigh_items(items, bias):
    acc = bias
    for item in items:
        if item.enabled and item.size > 10:
            acc = acc + item.size * 2
        else:
            acc = acc - item.cost
    return {"total": acc, "count": len(items)}


def weigh_entries(entries, offset):
    total = offset
    for entry in entries:
        if entry.enabled and entry.size > 10:
            total = total + entry.size * 2
        else:
            total = total - entry.cost
    return {"total": total, "count": len(entries)}
"#;

const MIXED_TYPESCRIPT: &str = r#"export function sumOrders(orders: Order[], floor: number): number {
  let acc = floor;
  for (const order of orders) {
    if (order.active && order.amount > 10) {
      acc = acc + order.amount * 2;
    } else {
      acc = acc - order.fee;
    }
  }
  return Math.max(acc, floor);
}

export function sumInvoices(invoices: Order[], base: number): number {
  let total = base;
  for (const invoice of invoices) {
    if (invoice.active && invoice.amount > 10) {
      total = total + invoice.amount * 2;
    } else {
      total = total - invoice.fee;
    }
  }
  return Math.max(total, base);
}
"#;

const MIXED_NIX: &str = r#"{ lib, pkgs, ... }:
{
  mkServiceA = name: port: {
    description = "service ${name}";
    after = [ "network.target" ];
    serviceConfig = { ExecStart = "${pkgs.hello}/bin/hello --port ${toString port}"; Restart = "always"; User = name; };
    wantedBy = [ "multi-user.target" ];
  };
  mkServiceB = svc: listen: {
    description = "service ${svc}";
    after = [ "network.target" ];
    serviceConfig = { ExecStart = "${pkgs.hello}/bin/hello --port ${toString listen}"; Restart = "always"; User = svc; };
    wantedBy = [ "multi-user.target" ];
  };
}
"#;

const MIXED_NICKEL: &str = r#"{
  make_alpha = fun name size => {
    label = "job-%{name}",
    replicas = if size > 10 then size * 2 else size + 1,
    tags = ["batch", "nightly", name],
    limits = { cpu = size, memory = size * 512 },
  },
  make_beta = fun job count => {
    label = "job-%{job}",
    replicas = if count > 10 then count * 2 else count + 1,
    tags = ["batch", "nightly", job],
    limits = { cpu = count, memory = count * 512 },
  },
}
"#;

const MIXED_LEAN: &str = r#"namespace Poly

def scoreLeft (items : List Int) (bias : Int) : Int :=
  let acc := items.foldl (fun s x => if x > 10 then s + x * 2 else s - 1) bias
  if acc > 0 then acc else bias

def scoreRight (entries : List Int) (offset : Int) : Int :=
  let total := entries.foldl (λ t y => if y > 10 then t + y * 2 else t - 1) offset
  if total > 0 then total else offset

end Poly
"#;

/// Exact clone pairs `(path, left symbol, right symbol)` reported for `doc`.
fn exact_pairs(report: &Value) -> Vec<(String, String, String)> {
    let mut pairs: Vec<_> = report["matches"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|m| m["exact_ast_match"] == "exact-normalized-ast")
        .map(|m| {
            assert_eq!(m["left"]["path"], m["right"]["path"], "{m}");
            (
                m["left"]["path"].as_str().unwrap().to_owned(),
                m["left"]["symbol"].as_str().unwrap().to_owned(),
                m["right"]["symbol"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    pairs.sort();
    pairs
}

#[test]
fn lang_all_detects_clones_in_every_language_and_extracts_only_rust() {
    let root = TempRoot::new("lang-all");
    let repo = root.0.join("poly");
    let files = [
        ("src/lib.rs", MIXED_RUST),
        ("py/tools.py", MIXED_PYTHON),
        ("web/stats.ts", MIXED_TYPESCRIPT),
        ("nix/default.nix", MIXED_NIX),
        ("cfg/policy.ncl", MIXED_NICKEL),
        ("lean/Poly.lean", MIXED_LEAN),
    ];
    for (rel, text) in files {
        write_file(&repo.join(rel), text);
    }
    let repo_str = repo.to_str().unwrap();

    // Default: Rust only, exactly as before `--lang` existed.
    let rust_only = run_vein_json(&["--min-tokens", "15", repo_str]);
    assert_eq!(rust_only["files_indexed"], 1, "{rust_only}");
    assert_eq!(
        exact_pairs(&rust_only),
        [(
            "src/lib.rs".into(),
            "score_alpha".into(),
            "score_beta".into()
        )]
    );

    let all = run_vein_json(&["--lang", "all", "--min-tokens", "15", repo_str]);
    assert_eq!(all["files_indexed"], 6, "{all}");
    let expected: Vec<(String, String, String)> = [
        ("cfg/policy.ncl", "make_alpha", "make_beta"),
        ("lean/Poly.lean", "Poly::scoreLeft", "Poly::scoreRight"),
        ("nix/default.nix", "mkServiceA", "mkServiceB"),
        ("py/tools.py", "weigh_items", "weigh_entries"),
        ("src/lib.rs", "score_alpha", "score_beta"),
        ("web/stats.ts", "sumOrders", "sumInvoices"),
    ]
    .iter()
    .map(|(p, l, r)| ((*p).to_owned(), (*l).to_owned(), (*r).to_owned()))
    .collect();
    assert_eq!(exact_pairs(&all), expected, "{all}");

    // `--lang lean` scans only `.lean` files and prints the language summary.
    let lean_only = run_vein(&["--lang", "lean", "--min-tokens", "15", repo_str]);
    assert!(lean_only.status.success());
    let lean_human = String::from_utf8_lossy(&lean_only.stdout);
    assert!(
        lean_human.starts_with("vein: languages: lean=1\nvein: indexed 1 files"),
        "{lean_human}"
    );

    // A language subset scans only those files, and the human report names them.
    let subset = run_vein(&["--lang", "py,ts", "--min-tokens", "15", repo_str]);
    assert!(subset.status.success());
    let human = String::from_utf8_lossy(&subset.stdout);
    assert!(
        human.starts_with("vein: languages: python=1 typescript=1\nvein: indexed 2 files"),
        "{human}"
    );

    // Extraction rewrites the Rust pair; every other language gets a descriptive Tier 2 plan
    // and stays byte-for-byte untouched.
    let applied = run_vein_json(&[
        "--lang",
        "all",
        "--min-tokens",
        "15",
        "--extract",
        "--apply",
        repo_str,
    ]);
    assert_eq!(action_kinds(&applied), ["same-file-delegate"], "{applied}");
    let non_rust_details: Vec<&str> = applied["plan"]["manual_plans"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|p| p["reason"]["reason"] == "not-auto-extractable")
        .map(|p| p["reason"]["detail"].as_str().unwrap())
        .collect();
    for lang in ["lean", "nickel", "nix", "python", "typescript"] {
        let detail = format!("{lang} source: automatic extraction supports Rust only");
        assert!(non_rust_details.contains(&detail.as_str()), "{applied}");
    }
    for (rel, text) in &files[1..] {
        assert_eq!(fs::read_to_string(repo.join(rel)).unwrap(), *text, "{rel}");
    }
    assert_ne!(
        fs::read_to_string(repo.join("src/lib.rs")).unwrap(),
        MIXED_RUST
    );
}

#[test]
fn semantic_parameterize_lifts_unsuffixed_literals_through_inherent_calls() {
    let src = r#"pub fn hash_a(bytes: &[u8]) -> usize {
    let mut acc: usize = 0;
    for b in bytes {
        acc = acc.wrapping_mul(31).wrapping_add(*b as usize);
    }
    acc
}

pub fn hash_b(raw: &[u8]) -> usize {
    let mut total: usize = 0;
    for item in raw {
        total = total.wrapping_mul(37).wrapping_add(*item as usize);
    }
    total
}
"#;
    // `--parameterize` alone cannot type the unsuffixed `31`/`37`; `--semantic` can.
    let root = TempRoot::new("semantic-off");
    let crate_dir = fixture_crate(&root, src);
    let plain = run_vein_json(&[
        "--extract",
        "--parameterize",
        "--min-tokens",
        "15",
        crate_dir.to_str().unwrap(),
    ]);
    assert!(action_kinds(&plain).is_empty(), "{plain}");
    assert_eq!(
        plain["plan"]["manual_plans"][0]["reason"]["reason"],
        "literal-divergence"
    );

    let out = assert_flag_enables_verified_extraction(
        src,
        &[],
        &["--parameterize", "--semantic"],
        "15",
        &["parameterized-delegate"],
    );
    assert!(
        out.contains("fn hash_a_shared(bytes: &[u8], param_0: usize) -> usize"),
        "{out}"
    );
    assert!(out.contains("acc.wrapping_mul(param_0)"), "{out}");
    assert!(out.contains("self::hash_a_shared(bytes, 31)"), "{out}");
    assert!(out.contains("self::hash_a_shared(raw, 37)"), "{out}");
}

#[test]
fn extract_blocks_extracts_identical_inner_loop_and_compiles() {
    let src = r#"pub fn total(items: &[u64], bias: u64) -> u64 {
    let mut sum: u64 = bias;
    for v in items {
        sum = sum.wrapping_add(*v);
        sum ^= v.rotate_left(3);
        sum = sum.wrapping_mul(0x9e37);
    }
    if sum > 1000 {
        sum -= bias.count_ones() as u64;
    }
    let label = format!("{sum}");
    label.len() as u64 + sum
}

pub fn checksum(data: &[u64]) -> u64 {
    let names = ["a", "b", "c"];
    let mut acc = 7u64;
    for x in data {
        acc = acc.wrapping_add(*x);
        acc ^= x.rotate_left(3);
        acc = acc.wrapping_mul(0x9e37);
    }
    names.iter().map(|n| n.len() as u64).sum::<u64>() ^ acc
}
"#;
    // `--extract-blocks` turns on block detection by itself (no `--blocks` needed).
    let out = assert_flag_enables_verified_extraction(
        src,
        &["--blocks"],
        &["--extract-blocks"],
        "10",
        &["sub-block-extract"],
    );
    assert!(out.contains("fn total_block_shared("), "{out}");
    assert_eq!(out.matches("total_block_shared(").count(), 3, "{out}");
    assert_eq!(out.matches("rotate_left(3)").count(), 1, "{out}");
}

#[test]
fn extract_traits_extracts_field_helper_and_shared_trait_and_compiles() {
    let src = r#"pub struct Left {
    items: Vec<u32>,
    scale: u32,
    tag: u8,
}

pub struct Right {
    name: String,
    items: Vec<u32>,
    scale: u32,
}

impl Left {
    pub fn weighted(&self, bias: u32) -> u32 {
        let mut out = bias;
        for s in &self.items {
            out = out.wrapping_add(s.wrapping_mul(self.scale));
        }
        out
    }

    pub fn peak(&self) -> u32 {
        let mut best = 0u32;
        for s in &self.items {
            if *s > best {
                best = *s;
            }
        }
        best.wrapping_mul(self.scale)
    }
}

impl Right {
    pub fn weighted(&self, offset: u32) -> u32 {
        let mut acc = offset;
        for v in &self.items {
            acc = acc.wrapping_add(v.wrapping_mul(self.scale));
        }
        acc
    }

    pub fn peak(&self) -> u32 {
        let mut top = 0u32;
        for v in &self.items {
            if *v > top {
                top = *v;
            }
        }
        top.wrapping_mul(self.scale)
    }
}

pub struct Meter {
    values: Vec<u16>,
    weight: u64,
}

pub struct Gauge {
    weight: u64,
    values: Vec<u16>,
    unit: String,
}

impl Meter {
    pub fn total(&self) -> u64 {
        let mut sum = 0u64;
        for v in &self.values {
            sum = sum.wrapping_add(u64::from(*v) ^ self.weight);
        }
        sum
    }
}

impl Gauge {
    pub fn total(&self) -> u64 {
        let mut all = 0u64;
        for x in &self.values {
            all = all.wrapping_add(u64::from(*x) ^ self.weight);
        }
        all
    }
}
"#;
    let out = assert_flag_enables_verified_extraction(
        src,
        &[],
        &["--extract-traits"],
        "15",
        &["cross-struct-field-helper", "cross-struct-trait-extract"],
    );
    // Single-method pair (`Meter::total`/`Gauge::total`) -> one shared field helper.
    assert!(out.contains("fn total_shared("), "{out}");
    // Two-method pair (`weighted` + `peak` on `Left`/`Right`) -> one shared trait.
    assert!(out.contains("trait LeftRightShared"), "{out}");
    assert!(out.contains("impl LeftRightShared for Left"), "{out}");
    assert!(out.contains("impl LeftRightShared for Right"), "{out}");
    assert!(
        out.contains("<Self as LeftRightShared>::weighted(self, bias)"),
        "{out}"
    );
}

#[test]
fn parameterize_closures_lifts_differing_methods_into_generic_helper_and_compiles() {
    let src = r#"pub fn add_all(bytes: &[u8]) -> usize {
    let mut acc: usize = 0;
    for b in bytes {
        acc = acc.wrapping_add(*b as usize);
    }
    acc
}

pub fn sub_all(raw: &[u8]) -> usize {
    let mut total: usize = 0;
    for item in raw {
        total = total.wrapping_sub(*item as usize);
    }
    total
}
"#;
    let out = assert_flag_enables_verified_extraction(
        src,
        &[],
        &["--parameterize-closures"],
        "15",
        &["closure-parameterized-delegate"],
    );
    assert!(
        out.contains("fn add_all_shared<F: Fn(usize, usize) -> usize>("),
        "{out}"
    );
    assert!(out.contains("acc = op_0(acc, *b as usize);"), "{out}");
    assert!(
        out.contains("self::add_all_shared(bytes, |a, b| a.wrapping_add(b))"),
        "{out}"
    );
    assert!(
        out.contains("self::add_all_shared(raw, |a, b| a.wrapping_sub(b))"),
        "{out}"
    );
}
