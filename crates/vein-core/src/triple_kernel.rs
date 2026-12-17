//! Pure, zero-I/O triple-kernel Lean 4.35 verification specification and verdict parsers.
//!
//! Enforces the Noble/Vein 3-kernel admission policy:
//! 1. Strict 3-axiom allowlist: `["propext", "Classical.choice", "Quot.sound"]` ONLY
//!    (hard error on `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`,
//!    or any custom/native axiom).
//! 2. `nanoda_bin` under strict 8 MiB stack (`stack_size_bytes: 8_388_608`,
//!    `unpermitted_axiom_hard_error: true`, `unsafe_permit_all_axioms: false`).
//! 3. `con-ron --verified --jobs=1` with strict empty stderr and exact positive declaration count.
//! 4. `leanchecker-paranoid --fresh --from-export --verbose` with strict acceptance sentinel.
//!
//! Zero filesystem, process, clock, or environment I/O lives in this module; the CLI
//! adapter in `vein-cli` executes the subprocesses in an isolated temporary `.olean`
//! directory and passes captured stdout/stderr/NDJSON text into these pure validators.

use std::collections::{BTreeMap, BTreeSet};

use crate::lang::{Cursor, Tok, TokKind, is_ident_continue, is_ident_start, match_brackets};

/// Canonical 3-axiom allowlist matching Lean 4's foundational axioms.
pub const TRIPLE_KERNEL_PERMITTED_AXIOMS: [&str; 3] = [
    "propext",
    "Classical.choice",
    "Quot.sound",
];

/// Strict 8 MiB stack limit for `nanoda_bin` (`ulimit -s 8192`).
pub const TRIPLE_KERNEL_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Trust-model label emitted only when all three independent kernels pass.
pub const TRIPLE_KERNEL_TRUST_MODEL: &str =
    "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";

/// Required stdout sentinel from `leanchecker-paranoid --fresh --from-export --verbose`.
pub const PARANOID_ACCEPT_SENTINEL: &str = "Lean default kernel accepts the solution";

/// Diagnostics that fail closed if observed anywhere in `leanchecker-paranoid` output.
const PARANOID_FORBIDDEN_DIAGNOSTICS: [&str; 5] = [
    "rejects the solution",
    "(kernel)",
    "unknown constant",
    "uncaught exception",
    "error:",
];

/// Immutable verification policy for `--verify-triple-kernel`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TripleKernelPolicy {
    pub permitted_axioms: BTreeSet<String>,
    pub nanoda_stack_bytes: u64,
    pub con_ron_jobs: u8,
    pub require_paranoid_fresh: bool,
}

impl Default for TripleKernelPolicy {
    fn default() -> Self {
        Self {
            permitted_axioms: TRIPLE_KERNEL_PERMITTED_AXIOMS
                .iter()
                .map(|s| (*s).to_owned())
                .collect(),
            nanoda_stack_bytes: TRIPLE_KERNEL_NANODA_STACK_BYTES,
            con_ron_jobs: 1,
            require_paranoid_fresh: true,
        }
    }
}

/// Triple-kernel verification result for one Lean 4 module.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TripleKernelModuleReport {
    pub module_name: String,
    pub source_path: String,
    pub checked_declarations: Vec<String>,
    pub axioms: BTreeSet<String>,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_declarations_checked: usize,
    pub leanchecker_paranoid_passed: bool,
    pub trust_model: String,
    pub passed: bool,
    pub error: Option<String>,
}

/// Aggregated deterministic report returned by `--verify-triple-kernel`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TripleKernelReport {
    pub trust_model: String,
    pub nanoda_stack_size_bytes: u64,
    pub permitted_axioms: Vec<String>,
    pub modules_checked: usize,
    pub modules_passed: usize,
    pub modules_failed: usize,
    pub modules: Vec<TripleKernelModuleReport>,
}

impl TripleKernelReport {
    /// Build a sorted, deterministic report from per-module outcomes.
    pub fn from_modules(mut modules: Vec<TripleKernelModuleReport>) -> Self {
        modules.sort_by(|a, b| {
            a.source_path
                .cmp(&b.source_path)
                .then_with(|| a.module_name.cmp(&b.module_name))
        });
        let modules_checked = modules.len();
        let modules_passed = modules.iter().filter(|m| m.passed).count();
        let modules_failed = modules_checked.saturating_sub(modules_passed);
        Self {
            trust_model: TRIPLE_KERNEL_TRUST_MODEL.to_owned(),
            nanoda_stack_size_bytes: TRIPLE_KERNEL_NANODA_STACK_BYTES,
            permitted_axioms: TRIPLE_KERNEL_PERMITTED_AXIOMS
                .iter()
                .map(|s| (*s).to_owned())
                .collect(),
            modules_checked,
            modules_passed,
            modules_failed,
            modules,
        }
    }
}

/// Extract fully-qualified non-private exported Lean declaration names from `source`
/// (respecting `namespace ... end` nesting and ignoring comments/strings).
///
/// Prefers `theorem`/`lemma` roots when present so `leanexport` exports the exact proof
/// closure; also includes `def`/`abbrev`/`instance`/`axiom` declarations when needed so
/// modules with standalone definitions or forbidden axioms are never silently skipped.
pub fn extract_lean_export_roots(source: &str) -> Vec<String> {
    let toks = lex_lean_header_tokens(source);
    let brackets = match_brackets(&toks);
    let mut theorems: BTreeSet<String> = BTreeSet::new();
    let mut defs: BTreeSet<String> = BTreeSet::new();
    let mut namespaces: Vec<Vec<String>> = Vec::new();
    let mut sections: Vec<bool> = Vec::new(); // true = namespace, false = section

    let mut i = 0usize;
    let mut pending_private = false;
    while i < toks.len() {
        let tok = &toks[i];
        // Skip bracketed groups so local `def`/`let`/`theorem` inside proofs or attributes
        // do not pollute top-level declaration names.
        if (tok.is("(") || tok.is("[") || tok.is("{"))
            && let Some(close) = brackets[i]
        {
            i = close + 1;
            continue;
        }
        // Skip attributes `@[...]`
        if tok.is("@")
            && toks.get(i + 1).is_some_and(|t| t.is("["))
            && let Some(close) = brackets[i + 1]
        {
            i = close + 1;
            continue;
        }
        if tok.is_word("private") {
            pending_private = true;
            i += 1;
            continue;
        }
        if matches!(
            tok.text.as_str(),
            "protected" | "noncomputable" | "partial" | "unsafe" | "scoped" | "local" | "public"
        ) && tok.is_ident()
        {
            i += 1;
            continue;
        }
        if tok.is_word("namespace") {
            pending_private = false;
            if let Some(name_tok) = toks.get(i + 1).filter(|t| t.is_ident()) {
                let segs: Vec<String> = name_tok.text.split('.').map(str::to_owned).collect();
                namespaces.push(segs);
                sections.push(true);
                i += 2;
                continue;
            }
        }
        if tok.is_word("section") || tok.is_word("mutual") {
            pending_private = false;
            sections.push(false);
            i += 1;
            continue;
        }
        if tok.is_word("end") {
            pending_private = false;
            if let Some(was_ns) = sections.pop() {
                if was_ns {
                    namespaces.pop();
                }
            } else {
                namespaces.pop();
            }
            if toks.get(i + 1).is_some_and(|t| t.is_ident() && t.line == tok.line) {
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }

        let is_thm = tok.is_word("theorem") || tok.is_word("lemma");
        let is_def = tok.is_word("def") || tok.is_word("abbrev") || tok.is_word("axiom");
        if (is_thm || is_def)
            && let Some(name_tok) = toks.get(i + 1).filter(|t| t.is_ident())
        {
            let is_priv = pending_private;
            pending_private = false;
            if !is_priv && !name_tok.text.starts_with('_') {
                let mut fq_parts: Vec<&str> = namespaces
                    .iter()
                    .flat_map(|ns| ns.iter().map(String::as_str))
                    .collect();
                fq_parts.push(name_tok.text.as_str());
                let fq = fq_parts.join(".");
                if is_thm {
                    theorems.insert(fq);
                } else {
                    defs.insert(fq);
                }
            }
            i += 2;
            continue;
        }

        if tok.line != toks.get(i.saturating_sub(1)).map_or(0, |t| t.line) {
            pending_private = false;
        }
        i += 1;
    }

    if !theorems.is_empty() {
        // Also include any explicit top-level `axiom` or `def`? No: `leanexport` pulls
        // all transitive dependencies of the theorems automatically, and if an unreferenced
        // `axiom` exists we still want `#print axioms` / export to catch it!
        // Include all `theorems` and any `defs` that are `axiom`? Better: include all
        // theorems + defs so zero declarations in the module escape triple-kernel checking.
        theorems.extend(defs);
        theorems.into_iter().collect()
    } else {
        defs.into_iter().collect()
    }
}

fn lex_lean_header_tokens(source: &str) -> Vec<Tok> {
    let mut cur = Cursor::new(source);
    let mut toks = Vec::new();
    while let Some(c) = cur.peek() {
        let line = cur.line();
        if c.is_whitespace() {
            cur.bump();
            continue;
        }
        // `-- ...` line comment
        if c == '-' && cur.peek_at(1) == Some('-') {
            while cur.peek().is_some_and(|ch| ch != '\n') {
                cur.bump();
            }
            continue;
        }
        // `/- ... -/` nested block comment
        if c == '/' && cur.peek_at(1) == Some('-') {
            cur.bump_n(2);
            let mut depth = 1usize;
            while depth > 0 && !cur.at_end() {
                if cur.starts_with("/-") {
                    depth += 1;
                    cur.bump_n(2);
                } else if cur.starts_with("-/") {
                    depth -= 1;
                    cur.bump_n(2);
                } else {
                    cur.bump();
                }
            }
            continue;
        }
        // String literal
        if c == '"' {
            let start = cur.pos();
            cur.bump();
            while let Some(ch) = cur.peek() {
                if ch == '\\' {
                    cur.bump_n(2);
                } else if ch == '"' {
                    cur.bump();
                    break;
                } else {
                    cur.bump();
                }
            }
            toks.push(Tok::new(TokKind::Str, cur.slice(start, cur.pos()), line, cur.line()));
            continue;
        }
        // Char literal
        if c == '\'' && cur.peek_at(1).is_some() {
            let start = cur.pos();
            cur.bump();
            if cur.peek() == Some('\\') {
                cur.bump_n(2);
            } else {
                cur.bump();
            }
            if cur.peek() == Some('\'') {
                cur.bump();
                toks.push(Tok::new(TokKind::Str, cur.slice(start, cur.pos()), line, cur.line()));
                continue;
            }
            toks.push(Tok::new(TokKind::Punct, cur.slice(start, cur.pos()), line, cur.line()));
            continue;
        }
        // Guillemet-escaped identifier `«...»`
        if c == '«' {
            let start = cur.pos();
            cur.bump();
            while let Some(ch) = cur.peek() {
                cur.bump();
                if ch == '»' {
                    break;
                }
            }
            toks.push(Tok::new(TokKind::Ident, cur.slice(start, cur.pos()), line, cur.line()));
            continue;
        }
        // Dotted identifier (e.g., `Foo.bar_1`)
        if is_ident_start(c) {
            let start = cur.pos();
            cur.bump();
            while let Some(ch) = cur.peek() {
                if is_ident_continue(ch)
                    || ch == '\''
                    || ch == '!'
                    || ch == '?'
                    || (ch == '.' && cur.peek_at(1).is_some_and(is_ident_start))
                {
                    cur.bump();
                } else {
                    break;
                }
            }
            toks.push(Tok::new(TokKind::Ident, cur.slice(start, cur.pos()), line, line));
            continue;
        }
        cur.bump();
        toks.push(Tok::new(TokKind::Punct, c.to_string(), line, line));
    }
    toks
}

/// Render a standalone Lean 4 `#print axioms` probe importing `module_name` and inspecting
/// every declaration in `roots`.
pub fn render_print_axioms_probe(module_name: &str, roots: &[String]) -> String {
    let mut out = String::new();
    out.push_str("import ");
    out.push_str(module_name);
    out.push('\n');
    for root in roots {
        out.push_str("#print axioms ");
        out.push_str(root);
        out.push('\n');
    }
    out
}

/// Parse Lean 4.35 `#print axioms` stdout lines and return the per-declaration axiom sets.
///
/// Fails closed if any expected root is missing from stdout or if a line cannot be parsed.
pub fn parse_print_axioms_output(
    stdout: &str,
    expected_roots: &[String],
) -> Result<BTreeMap<String, BTreeSet<String>>, String> {
    let mut found: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(rest) = line.strip_prefix('\'')
            && let Some((decl, tail)) = rest.split_once('\'')
        {
            let tail = tail.trim();
            if tail == "does not depend on any axioms" {
                found.entry(decl.to_owned()).or_default();
            } else if let Some(list_raw) = tail.strip_prefix("depends on axioms:") {
                let inner = list_raw
                    .trim()
                    .strip_prefix('[')
                    .and_then(|s| s.strip_suffix(']'))
                    .ok_or_else(|| {
                        format!("malformed `#print axioms` list for `{decl}`: `{line}`")
                    })?;
                let set = found.entry(decl.to_owned()).or_default();
                for item in inner.split(',') {
                    let ax = item.trim();
                    if !ax.is_empty() {
                        set.insert(ax.to_owned());
                    }
                }
            }
        }
    }
    for root in expected_roots {
        if !found.contains_key(root) {
            return Err(format!(
                "`#print axioms` did not report declaration `{root}` (stdout: {stdout})"
            ));
        }
    }
    Ok(found)
}

/// Fail closed if `axioms` contains any axiom outside `policy.permitted_axioms`.
pub fn validate_permitted_axioms(
    axioms: &BTreeSet<String>,
    policy: &TripleKernelPolicy,
) -> Result<(), String> {
    let forbidden: Vec<&str> = axioms
        .iter()
        .filter(|ax| !policy.permitted_axioms.contains(ax.as_str()))
        .map(String::as_str)
        .collect();
    if !forbidden.is_empty() {
        return Err(format!(
            "unpermitted Lean axiom(s) detected: [{}] (allowed subset: [{}])",
            forbidden.join(", "),
            policy
                .permitted_axioms
                .iter()
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    Ok(())
}

/// Render the strict 8 MiB `nanoda_bin` JSON configuration targeting `export_file_path`.
pub fn render_nanoda_config_json(
    export_file_path: &str,
    policy: &TripleKernelPolicy,
) -> Result<String, String> {
    if policy.nanoda_stack_bytes != TRIPLE_KERNEL_NANODA_STACK_BYTES {
        return Err(format!(
            "nanoda stack size must equal strict 8 MiB ({TRIPLE_KERNEL_NANODA_STACK_BYTES} B), got {}",
            policy.nanoda_stack_bytes
        ));
    }
    let permitted: Vec<&str> = policy.permitted_axioms.iter().map(String::as_str).collect();
    let cfg = serde_json::json!({
        "export_file_path": export_file_path,
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": policy.nanoda_stack_bytes,
        "permitted_axioms": permitted,
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    serde_json::to_string_pretty(&cfg)
        .map_err(|e| format!("failed to serialize nanoda_bin config JSON: {e}"))
}

/// Parse `nanoda_bin`'s positive declaration count sentinel (`Checked N declarations with no errors`).
pub fn parse_nanoda_checked_count(stdout: &str) -> Result<usize, String> {
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Checked ")
            && let Some(num_str) = rest.strip_suffix(" declarations with no errors")
        {
            let count = parse_strict_positive_usize(num_str.trim(), "nanoda_bin")?;
            return Ok(count);
        }
    }
    Err(format!(
        "nanoda_bin exited without positive `Checked N declarations with no errors` sentinel (stdout: `{}`)",
        stdout.trim()
    ))
}

/// Strict fail-closed parser for `con-ron --verified --jobs=1` stdout/stderr.
pub fn parse_con_ron_verified_count(stdout: &str, stderr: &str) -> Result<usize, String> {
    if !stderr.is_empty() {
        return Err(format!(
            "con-ron --verified emitted non-empty stderr: {stderr:?}"
        ));
    }
    let lines: Vec<&str> = stdout.lines().collect();
    if lines.len() != 1 {
        return Err(format!(
            "con-ron --verified expected exact single verdict line, got {} line(s)",
            lines.len()
        ));
    }
    let line = lines[0];
    const PREFIX: &str = "con-ron: accepted ";
    const SUFFIX: &str = " declarations (--verified)";
    let Some(rest) = line.strip_prefix(PREFIX) else {
        return Err(format!("con-ron --verified malformed verdict line: `{line}`"));
    };
    let Some(num_str) = rest.strip_suffix(SUFFIX) else {
        return Err(format!(
            "con-ron --verified verdict missing `(--verified)` suffix: `{line}`"
        ));
    };
    parse_strict_positive_usize(num_str, "con-ron --verified")
}

/// Validate `leanchecker-paranoid --fresh --from-export --verbose` stdout/stderr.
pub fn validate_paranoid_output(stdout: &str, stderr: &str) -> Result<(), String> {
    if !stdout.lines().any(|line| line.trim() == PARANOID_ACCEPT_SENTINEL) {
        return Err(format!(
            "leanchecker-paranoid missing required stdout sentinel `{PARANOID_ACCEPT_SENTINEL}` (stdout=`{}`)",
            stdout.trim()
        ));
    }
    let combined = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for forbidden in PARANOID_FORBIDDEN_DIAGNOSTICS {
        if combined.contains(forbidden) {
            return Err(format!(
                "unexpected diagnostic `{forbidden}` in leanchecker-paranoid output"
            ));
        }
    }
    Ok(())
}

/// Scan a `leanexport` 3.1.0 NDJSON stream and return the sorted set of all declared
/// axiom names present in the exported kernel DAG.
pub fn scan_ndjson_export_axioms(ndjson: &str) -> Result<BTreeSet<String>, String> {
    let mut names: BTreeMap<u64, String> = BTreeMap::new();
    names.insert(0, String::new());
    let mut axioms: BTreeSet<String> = BTreeSet::new();

    for (line_idx, raw_line) in ndjson.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        let val: serde_json::Value = serde_json::from_str(line).map_err(|e| {
            format!(
                "invalid leanexport NDJSON at line {}: {e}",
                line_idx + 1
            )
        })?;
        let Some(obj) = val.as_object() else {
            continue;
        };
        // `leanexport` 3.1.0 name table record:
        // `{"in": id, "str": {"pre": p, "str": s}}` or `{"in": id, "num": {"pre": p, "num": n}}`
        let name_obj = obj
            .get("inName")
            .and_then(serde_json::Value::as_object)
            .unwrap_or(obj);
        if let Some(id) = name_obj.get("in").and_then(serde_json::Value::as_u64) {
            if let Some(s_obj) = name_obj.get("str").and_then(serde_json::Value::as_object)
                && let Some(pre) = s_obj.get("pre").and_then(serde_json::Value::as_u64)
                && let Some(seg) = s_obj.get("str").and_then(serde_json::Value::as_str)
            {
                let full = match names.get(&pre).filter(|p| !p.is_empty()) {
                    Some(prefix) => format!("{prefix}.{seg}"),
                    None => seg.to_owned(),
                };
                names.insert(id, full);
            } else if let Some(n_obj) = name_obj.get("num").and_then(serde_json::Value::as_object)
                && let Some(pre) = n_obj.get("pre").and_then(serde_json::Value::as_u64)
                && let Some(num) = n_obj.get("num").and_then(serde_json::Value::as_u64)
            {
                let full = match names.get(&pre).filter(|p| !p.is_empty()) {
                    Some(prefix) => format!("{prefix}.{num}"),
                    None => num.to_string(),
                };
                names.insert(id, full);
            }
        }
        // `{"axiom": {"name": name_id, ...}}`
        if let Some(ax_obj) = obj.get("axiom").and_then(serde_json::Value::as_object)
            && let Some(name_id) = ax_obj.get("name").and_then(serde_json::Value::as_u64)
        {
            let resolved = names
                .get(&name_id)
                .cloned()
                .ok_or_else(|| format!("leanexport axiom references unknown name id {name_id}"))?;
            axioms.insert(resolved);
        }
    }
    Ok(axioms)
}

fn parse_strict_positive_usize(num_str: &str, tool: &str) -> Result<usize, String> {
    if num_str.is_empty()
        || !num_str.bytes().all(|b| b.is_ascii_digit())
        || num_str.starts_with('0')
    {
        return Err(format!(
            "{tool} verdict count `{num_str}` is not a strict positive decimal integer"
        ));
    }
    let count = num_str
        .parse::<usize>()
        .map_err(|e| format!("{tool} verdict count `{num_str}` failed integer parse: {e}"))?;
    if count == 0 {
        return Err(format!("{tool} accepted 0 declarations (fail-closed)"));
    }
    Ok(count)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extract_roots_tracks_namespaces_and_skips_private() {
        let src = r#"
namespace Noble.Certs
  private theorem helper : True := trivial
  theorem add_zero_eq (n : Nat) : n + 0 = n := Nat.add_zero n
  section Inner
    lemma mul_one_eq (n : Nat) : n * 1 = n := Nat.mul_one n
  end Inner
end Noble.Certs
def top_def (x : Nat) : Nat := x + 1
"#;
        let roots = extract_lean_export_roots(src);
        assert_eq!(
            roots,
            vec![
                "Noble.Certs.add_zero_eq".to_owned(),
                "Noble.Certs.mul_one_eq".to_owned(),
                "top_def".to_owned(),
            ]
        );
    }

    #[test]
    fn print_axioms_parser_and_validator_enforce_three_axiom_subset() {
        let stdout = "\
'ok_thm' does not depend on any axioms\n\
'class_thm' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
        let roots = vec!["ok_thm".to_owned(), "class_thm".to_owned()];
        let parsed = parse_print_axioms_output(stdout, &roots).expect("valid print axioms");
        let mut all = BTreeSet::new();
        for set in parsed.values() {
            all.extend(set.iter().cloned());
        }
        assert!(validate_permitted_axioms(&all, &TripleKernelPolicy::default()).is_ok());

        for bad_ax in [
            "sorryAx",
            "Lean.ofReduceBool",
            "Lean.ofReduceNat",
            "Lean.trustCompiler",
            "bad_thm._native.native_decide.ax_1_1",
        ] {
            let mut bad = all.clone();
            bad.insert(bad_ax.to_owned());
            let err = validate_permitted_axioms(&bad, &TripleKernelPolicy::default())
                .expect_err("forbidden axiom must fail closed");
            assert!(err.contains(bad_ax), "{err}");
        }
    }

    #[test]
    fn nanoda_config_and_verdict_parsers_are_fail_closed() {
        let policy = TripleKernelPolicy::default();
        let cfg = render_nanoda_config_json("/tmp/x.ndjson", &policy).expect("config");
        assert!(cfg.contains("\"stack_size_bytes\": 8388608"));
        assert!(cfg.contains("\"unpermitted_axiom_hard_error\": true"));
        assert!(cfg.contains("\"unsafe_permit_all_axioms\": false"));

        let mut bad_policy = policy.clone();
        bad_policy.nanoda_stack_bytes = 16_777_216;
        assert!(render_nanoda_config_json("/tmp/x.ndjson", &bad_policy).is_err());

        assert_eq!(
            parse_nanoda_checked_count("Checked 39 declarations with no errors\n").expect("ok"),
            39
        );
        assert!(parse_nanoda_checked_count("Checked 0 declarations with no errors\n").is_err());
        assert!(parse_nanoda_checked_count("all good\n").is_err());

        assert_eq!(
            parse_con_ron_verified_count("con-ron: accepted 24 declarations (--verified)\n", "")
                .expect("ok"),
            24
        );
        assert!(
            parse_con_ron_verified_count("con-ron: accepted 24 declarations (--verified)\n", " ")
                .is_err()
        );
        assert!(
            parse_con_ron_verified_count("con-ron: accepted 24 declarations (--trusted)\n", "")
                .is_err()
        );
        assert!(
            parse_con_ron_verified_count("con-ron: accepted 0 declarations (--verified)\n", "")
                .is_err()
        );

        assert!(validate_paranoid_output("Lean default kernel accepts the solution\n", "").is_ok());
        assert!(validate_paranoid_output("Lean default kernel accepts the solution\n", "error: x").is_err());
        assert!(validate_paranoid_output("ok\n", "").is_err());
    }

    #[test]
    fn ndjson_axiom_scanner_resolves_hierarchical_names() {
        let ndjson = "\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Lean\"}}\n\
{\"in\":2,\"str\":{\"pre\":1,\"str\":\"ofReduceBool\"}}\n\
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n\
{\"axiom\":{\"name\":3,\"levelParams\":[],\"type\":0}}\n\
{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":0}}\n";
        let axs = scan_ndjson_export_axioms(ndjson).expect("scan ndjson");
        assert!(axs.contains("propext"));
        assert!(axs.contains("Lean.ofReduceBool"));
        assert!(validate_permitted_axioms(&axs, &TripleKernelPolicy::default()).is_err());
    }
}
