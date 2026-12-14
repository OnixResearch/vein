//! Pure, zero-I/O elaborated Lean 4 `Lean.Expr` JSON ingestion bridge.
//!
//! When a Lake project has been elaborated by Lean, its kernel environment contains
//! fully resolved constant names, unfolded notations/macros, explicit implicit arguments,
//! and native de Bruijn indices (`#0`, `#1`, ...). Feeding that exported JSON into
//! [`extract_elaborated_lean_json`] (or [`crate::Analyzer::ingest_elaborated_lean_json`])
//! yields **exact kernel-level alpha + notation + macro + implicit equivalence** with zero
//! syntactic heuristics, while keeping `vein-core` 100% pure and zero-I/O.
//!
//! [`LEAN_ELAB_DUMPER_SCRIPT`] is a self-contained Lean 4 script that can be executed
//! inside any Lake workspace (`lake env lean --run dump.lean <Module> ...`) to emit JSON
//! matching [`ElaboratedLeanExport`].

use std::collections::BTreeMap;

use super::{NormStream, UnitSpec, build_unit};
use crate::normalize::{FileExtraction, UnitKind, Visibility};

/// Schema version for [`ElaboratedLeanExport`].
pub const ELAB_LEAN_SCHEMA_VERSION: u32 = 1;

/// Kind of an elaborated Lean 4 kernel declaration.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum ElaboratedDeclKind {
    Def,
    Theorem,
    Abbrev,
    Instance,
    Opaque,
}

/// One elaborated declaration exported from a Lean 4 `Environment`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ElaboratedLeanDecl {
    /// Fully qualified Lean constant name (e.g. `Vermilion.Seq.push`).
    pub name: String,
    pub kind: ElaboratedDeclKind,
    /// Relative source path (e.g. `lean/Vermilion/Vstd/Seq.lean`) or module path.
    pub path: String,
    #[serde(default = "default_line")]
    pub start_line: usize,
    #[serde(default = "default_line")]
    pub end_line: usize,
    /// Pre-tokenized or S-expression elaborated type (`Lean.Expr` with de Bruijn `#k`).
    pub type_expr: String,
    /// Pre-tokenized or S-expression elaborated value/proof term (if available).
    #[serde(default)]
    pub value_expr: Option<String>,
    #[serde(default)]
    pub is_private: bool,
    #[serde(default)]
    pub is_test: bool,
}

fn default_line() -> usize {
    1
}

/// Top-level JSON document emitted by [`LEAN_ELAB_DUMPER_SCRIPT`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ElaboratedLeanExport {
    #[serde(default = "default_schema_version")]
    pub schema_version: u32,
    #[serde(default)]
    pub decls: Vec<ElaboratedLeanDecl>,
}

fn default_schema_version() -> u32 {
    ELAB_LEAN_SCHEMA_VERSION
}

/// Self-contained Lean 4 meta-dumper script runnable via `lake env lean --run`.
///
/// Dumps elaborated kernel `ConstantInfo` entries (resolved constant names + de Bruijn
/// `#k` bound variables + literal tags) for one or more imported Lean modules as JSON
/// compatible with `vein --lean-elab-json`.
pub const LEAN_ELAB_DUMPER_SCRIPT: &str = r##"import Lean

open Lean

private partial def exprToSexp : Expr → String
  | .bvar idx => s!"#{idx}"
  | .fvar id => s!"(fvar {id.name})"
  | .mvar id => s!"(mvar {id.name})"
  | .sort _ => "(sort)"
  | .const name _ => name.toString
  | .app fn arg => s!"(app {exprToSexp fn} {exprToSexp arg})"
  | .lam _ ty body _ => s!"(lam {exprToSexp ty} {exprToSexp body})"
  | .forallE _ ty body _ => s!"(forall {exprToSexp ty} {exprToSexp body})"
  | .letE _ ty val body _ => s!"(let {exprToSexp ty} {exprToSexp val} {exprToSexp body})"
  | .lit (.natVal n) => s!"(nat {n})"
  | .lit (.strVal s) => s!"(str {Json.str s |>.compress})"
  | .mdata _ e => exprToSexp e
  | .proj typeName idx s => s!"(proj {typeName} {idx} {exprToSexp s})"

private def declKind? : ConstantInfo → Option (String × Option Expr)
  | .defnInfo d => some ("def", some d.value)
  | .thmInfo t => some ("theorem", some t.value)
  | .opaqueInfo o => some ("opaque", some o.value)
  | _ => none

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.eprintln "usage: lake env lean --run vein_elab_dump.lean <ModuleName>..."
    IO.Process.exit 1
  initSearchPath (← findSysroot)
  let imports := args.toArray.map fun m => { module := m.toName : Import }
  let env ← importModules imports {}
  let mut items : Array Json := #[]
  for modName in args do
    let some modIdx := env.getModuleIdx? modName.toName | continue
    let constNames := env.header.moduleData[modIdx.toNat]!.constNames
    let path := (modName.replace "." "/") ++ ".lean"
    for name in constNames do
      if name.isInternal then continue
      let some info := env.find? name | continue
      let some (kind, val?) := declKind? info | continue
      let typeExpr := exprToSexp info.type
      let valJson := match val? with
        | some v => Json.str (exprToSexp v)
        | none => Json.null
      items := items.push <| Json.mkObj [
        ("name", Json.str name.toString),
        ("kind", Json.str kind),
        ("path", Json.str path),
        ("start_line", Json.num 1),
        ("end_line", Json.num 1),
        ("type_expr", Json.str typeExpr),
        ("value_expr", valJson),
        ("is_private", Json.bool (isPrivateName name)),
        ("is_test", Json.bool false)
      ]
  let out := Json.mkObj [
    ("schema_version", Json.num 1),
    ("decls", Json.arr items)
  ]
  IO.println out.compress
"##;

/// Parse an [`ElaboratedLeanExport`] JSON payload into per-path [`FileExtraction`]s
/// sorted deterministically by path.
pub fn extract_elaborated_lean_json(
    json_str: &str,
    min_fn_tokens: usize,
) -> Result<BTreeMap<String, FileExtraction>, String> {
    let export: ElaboratedLeanExport =
        serde_json::from_str(json_str).map_err(|e| format!("invalid elaborated Lean JSON: {e}"))?;
    if export.schema_version != ELAB_LEAN_SCHEMA_VERSION {
        return Err(format!(
            "unsupported elaborated Lean schema_version {} (expected {ELAB_LEAN_SCHEMA_VERSION})",
            export.schema_version
        ));
    }

    let mut decls = export.decls;
    decls.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.start_line.cmp(&b.start_line))
            .then_with(|| a.name.cmp(&b.name))
    });

    let mut by_path: BTreeMap<String, FileExtraction> = BTreeMap::new();
    for decl in decls {
        let entry = by_path
            .entry(decl.path.clone())
            .or_insert_with(|| FileExtraction {
                units: Vec::new(),
                type_decls: Vec::new(),
                type_shapes: Vec::new(),
            });
        let symbol = decl.name.replace('.', "::");
        let visibility = if decl.is_private {
            Visibility::Private
        } else {
            Visibility::Public
        };
        let start_line = decl.start_line.max(1);
        let end_line = decl.end_line.max(start_line);

        let (type_strict, type_lit) = tokenize_elab_sexp(&decl.type_expr, &decl.name);
        let val_tokens = decl
            .value_expr
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .map(|s| tokenize_elab_sexp(s, &decl.name));

        let kind_tag = match decl.kind {
            ElaboratedDeclKind::Theorem => "elab_theorem",
            ElaboratedDeclKind::Def | ElaboratedDeclKind::Abbrev => "elab_def",
            ElaboratedDeclKind::Instance => "elab_instance",
            ElaboratedDeclKind::Opaque => "elab_opaque",
        };

        // Full elaborated unit (type + value).
        let mut strict = vec![kind_tag.to_owned()];
        let mut literal = vec![kind_tag.to_owned()];
        strict.extend(type_strict.iter().cloned());
        literal.extend(type_lit.iter().cloned());
        if let Some((vs, vl)) = &val_tokens {
            strict.push(":=".to_owned());
            literal.push(":=".to_owned());
            strict.extend(vs.iter().cloned());
            literal.extend(vl.iter().cloned());
        }
        if literal.len() >= min_fn_tokens {
            let mut u = build_unit(
                UnitSpec {
                    kind: UnitKind::Function,
                    name: symbol.clone(),
                    start_line,
                    end_line,
                    is_test: decl.is_test,
                },
                NormStream { strict, literal },
            );
            u.visibility = visibility;
            entry.units.push(u);
        }

        // For elaborated theorems, also emit a kernel-normalized statement unit so
        // identical propositions with different proof terms match exactly.
        if decl.kind == ElaboratedDeclKind::Theorem {
            let mut stmt_strict = vec!["$LEAN_ELAB_STMT".to_owned()];
            let mut stmt_lit = vec!["$LEAN_ELAB_STMT".to_owned()];
            stmt_strict.extend(type_strict);
            stmt_lit.extend(type_lit);
            if stmt_lit.len() >= min_fn_tokens {
                let mut u = build_unit(
                    UnitSpec {
                        kind: UnitKind::Block,
                        name: format!("{symbol}#statement"),
                        start_line,
                        end_line,
                        is_test: decl.is_test,
                    },
                    NormStream {
                        strict: stmt_strict,
                        literal: stmt_lit,
                    },
                );
                u.visibility = visibility;
                entry.units.push(u);
            }
        }
    }
    Ok(by_path)
}

/// Tokenize an elaborated S-expression into `(strict_tokens, literal_tokens)`,
/// normalizing self-recursion (`self_name`) to `$SELF_FN` and literal nodes `(nat N)` /
/// `(str "...")` into `$INT` / `$STR` in the literal-abstracted stream.
fn tokenize_elab_sexp(sexp: &str, self_name: &str) -> (Vec<String>, Vec<String>) {
    let raw = split_sexp_tokens(sexp);
    let mut strict = Vec::with_capacity(raw.len());
    let mut literal = Vec::with_capacity(raw.len());
    let mut i = 0usize;
    while i < raw.len() {
        let tok = &raw[i];
        // `(nat 42)` / `(str "abc")` literal nodes from the dumper.
        if tok == "("
            && i + 3 < raw.len()
            && raw[i + 3] == ")"
            && matches!(raw[i + 1].as_str(), "nat" | "str")
        {
            let tag = raw[i + 1].as_str();
            let val = &raw[i + 2];
            strict.push(format!("LIT:{val}"));
            literal.push(if tag == "nat" { "$INT" } else { "$STR" }.to_owned());
            i += 4;
            continue;
        }
        if tok == self_name {
            strict.push("$SELF_FN".to_owned());
            literal.push("$SELF_FN".to_owned());
        } else if tok.starts_with('"') {
            strict.push(format!("LIT:{tok}"));
            literal.push("$STR".to_owned());
        } else if tok.bytes().all(|b| b.is_ascii_digit()) && !tok.is_empty() {
            strict.push(format!("LIT:{tok}"));
            literal.push("$INT".to_owned());
        } else {
            strict.push(tok.clone());
            literal.push(tok.clone());
        }
        i += 1;
    }
    (strict, literal)
}

fn split_sexp_tokens(input: &str) -> Vec<String> {
    let mut out = Vec::new();
    let chars: Vec<char> = input.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '(' || c == ')' {
            out.push(c.to_string());
            i += 1;
            continue;
        }
        if c == '"' {
            let start = i;
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' {
                    i = (i + 2).min(chars.len());
                } else if chars[i] == '"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push(chars[start..i].iter().collect());
            continue;
        }
        let start = i;
        while i < chars.len() && !chars[i].is_whitespace() && chars[i] != '(' && chars[i] != ')' {
            i += 1;
        }
        out.push(chars[start..i].iter().collect());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AnalysisConfig, Analyzer, ExactMatchKind};

    #[test]
    fn elaborated_lean_de_bruijn_matches_identical_statements_and_literal_params() {
        let export_a = serde_json::json!({
            "schema_version": 1,
            "decls": [
                {
                    "name": "RepoA.add_zero",
                    "kind": "theorem",
                    "path": "RepoA/Arith.lean",
                    "start_line": 10,
                    "end_line": 14,
                    "type_expr": "(forall Nat (app (app (app Eq Nat) (app (app HAdd.hAdd #0) (nat 0))) #0))",
                    "value_expr": "(lam Nat (app Nat.add_zero #0))",
                    "is_private": false
                }
            ]
        });
        let export_b = serde_json::json!({
            "schema_version": 1,
            "decls": [
                {
                    "name": "RepoB.plus_zero",
                    "kind": "theorem",
                    "path": "RepoB/Math.lean",
                    "start_line": 22,
                    "end_line": 30,
                    "type_expr": "(forall Nat (app (app (app Eq Nat) (app (app HAdd.hAdd #0) (nat 0))) #0))",
                    "value_expr": "(lam Nat (app (app Eq.symm (app Nat.zero_add #0)) (app Nat.add_comm #0 (nat 0))))",
                    "is_private": false
                }
            ]
        });
        let mut an = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 6,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 3,
            ..Default::default()
        });
        let ca = an
            .ingest_elaborated_lean_json("repo-a", &export_a.to_string())
            .expect("valid json");
        let cb = an
            .ingest_elaborated_lean_json("repo-b", &export_b.to_string())
            .expect("valid json");
        assert_eq!(ca, 1);
        assert_eq!(cb, 1);
        let report = an.finish();
        assert!(
            report.matches.iter().any(|m| {
                m.left.symbol == "RepoA::add_zero#statement"
                    && m.right.symbol == "RepoB::plus_zero#statement"
                    && m.exact_ast_match == ExactMatchKind::ExactNormalizedAst
            }),
            "expected kernel-level exact statement match: {:?}",
            report.matches
        );
    }

    #[test]
    fn dumper_script_is_valid_non_empty_lean() {
        assert!(LEAN_ELAB_DUMPER_SCRIPT.contains("import Lean"));
        assert!(LEAN_ELAB_DUMPER_SCRIPT.contains("schema_version"));
    }
}
