//! Pure, zero-I/O evaluator for `mneme-compiled-guards.v1` epistemic guard packs.
//!
//! Parses `~/.cache/vein/mneme-compiled-guards.json` (or explicit `--mneme-guards` packs)
//! and evaluates all four compiled rule kinds (`forbidden_call_pattern`,
//! `octet_tier0_pattern`, `vein_weaker_drift_rule`, `kamacite_contract_tightening`)
//! in `<5ms` over staged source blobs.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

/// Canonical schema identifier for compiled Mneme executable guard packs.
pub const MNEME_COMPILED_GUARDS_SCHEMA_V1: &str = "mneme-compiled-guards.v1";

fn default_guard_severity() -> String {
    "error".to_owned()
}

/// Flat compiled rule entry in `mneme-compiled-guards.v1`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CompiledGuardRule {
    pub rule_id: String,
    #[serde(default)]
    pub rule_blake3: String,
    pub kind: String,
    #[serde(default)]
    pub match_pattern: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope_glob: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub replacement_hint: Option<String>,
    #[serde(default = "default_guard_severity")]
    pub severity: String,
    #[serde(default)]
    pub rationale: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contract_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_len: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_len: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub required_substring: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub canonical_fn: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub required_guard_tokens: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lint_id: Option<String>,
}

/// Deterministic `mneme-compiled-guards.v1` compiled guard pack.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CompiledMnemeGuardPack {
    pub schema: String,
    #[serde(default)]
    pub compiled_blake3: String,
    #[serde(default)]
    pub source_playbook_entries: usize,
    #[serde(default)]
    pub rules: Vec<CompiledGuardRule>,
}

/// Single violation emitted by [`evaluate_compiled_mneme_guards`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MnemeGuardViolation {
    pub rule_id: String,
    pub rule_blake3: String,
    pub kind: String,
    pub severity: String,
    pub file_path: String,
    pub line: usize,
    pub matched_pattern: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub replacement_hint: Option<String>,
    pub rationale: String,
}

impl MnemeGuardViolation {
    /// Returns `true` when this violation has blocking `"error"` severity.
    #[must_use]
    pub fn is_error(&self) -> bool {
        !self.severity.eq_ignore_ascii_case("warning")
    }
}

/// Parse and validate a `mneme-compiled-guards.v1` JSON document.
pub fn parse_mneme_compiled_guards_json(raw: &str) -> Result<CompiledMnemeGuardPack, String> {
    let pack: CompiledMnemeGuardPack = serde_json::from_str(raw)
        .map_err(|e| format!("invalid mneme compiled guards JSON: {e}"))?;
    if pack.schema != MNEME_COMPILED_GUARDS_SCHEMA_V1 {
        return Err(format!(
            "unsupported mneme compiled guards schema `{}` (expected `{MNEME_COMPILED_GUARDS_SCHEMA_V1}`)",
            pack.schema
        ));
    }
    Ok(pack)
}

struct LazyViews<'a> {
    source: &'a str,
    is_rs: bool,
    is_ncl: bool,
    rust_no_tests: Option<String>,
    rust_with_tests: Option<String>,
    nickel: Option<String>,
}

impl<'a> LazyViews<'a> {
    fn new(file_path: &str, source: &'a str) -> Self {
        Self {
            source,
            is_rs: has_ascii_ext(file_path, ".rs"),
            is_ncl: has_ascii_ext(file_path, ".ncl"),
            rust_no_tests: None,
            rust_with_tests: None,
            nickel: None,
        }
    }

    fn rust_no_tests(&mut self) -> &str {
        self.rust_no_tests
            .get_or_insert_with(|| sanitize_rust_source(self.source, true))
            .as_str()
    }

    fn rust_with_tests(&mut self) -> &str {
        self.rust_with_tests
            .get_or_insert_with(|| sanitize_rust_source(self.source, false))
            .as_str()
    }

    fn nickel(&mut self) -> &str {
        self.nickel
            .get_or_insert_with(|| sanitize_nickel_source(self.source))
            .as_str()
    }
}

/// Evaluate all compiled Mneme guard rules against a single `(file_path, source)` pair.
#[must_use]
pub fn evaluate_compiled_mneme_guards(
    pack: &CompiledMnemeGuardPack,
    raw_path: &str,
    source: &str,
) -> Vec<MnemeGuardViolation> {
    let file_path = normalize_rel_path(raw_path);
    if pack.rules.is_empty() || file_path.is_empty() {
        return Vec::new();
    }

    let mut views = LazyViews::new(file_path, source);
    let mut violations = Vec::new();
    let mut seen: BTreeSet<(String, usize, String, String)> = BTreeSet::new();

    for rule in &pack.rules {
        if let Some(ref glob) = rule.scope_glob
            && !matches_scope_glob(file_path, glob)
        {
            continue;
        }
        match rule.kind.as_str() {
            "forbidden_call_pattern" | "octet_tier0_pattern" => {
                eval_pattern_rule(rule, file_path, &mut views, &mut violations, &mut seen);
            }
            "vein_weaker_drift_rule" => {
                eval_weaker_drift_rule(rule, file_path, &mut views, &mut violations, &mut seen);
            }
            "kamacite_contract_tightening" => {
                eval_kamacite_contract_rule(rule, file_path, &mut views, &mut violations, &mut seen);
            }
            _ => {}
        }
    }

    violations.sort_by(|left, right| {
        (
            left.file_path.as_str(),
            left.line,
            left.rule_id.as_str(),
            left.rule_blake3.as_str(),
        )
            .cmp(&(
                right.file_path.as_str(),
                right.line,
                right.rule_id.as_str(),
                right.rule_blake3.as_str(),
            ))
    });
    violations
}

fn eval_pattern_rule(
    rule: &CompiledGuardRule,
    file_path: &str,
    views: &mut LazyViews<'_>,
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
) {
    if rule.kind == "octet_tier0_pattern" && rule.scope_glob.is_none() && !views.is_rs {
        return;
    }
    if rule.match_pattern.is_empty() {
        return;
    }
    let scan_text: &str = if views.is_rs {
        let keep_tests = rule
            .scope_glob
            .as_deref()
            .is_some_and(|glob| glob.contains("test"));
        if keep_tests {
            views.rust_with_tests()
        } else {
            views.rust_no_tests()
        }
    } else if views.is_ncl {
        views.nickel()
    } else {
        views.source
    };

    for (idx, line) in scan_text.lines().enumerate() {
        if line.contains(rule.match_pattern.as_str()) {
            push_unique_violation(
                violations,
                seen,
                MnemeGuardViolation {
                    rule_id: rule.rule_id.clone(),
                    rule_blake3: rule.rule_blake3.clone(),
                    kind: rule.kind.clone(),
                    severity: normalize_severity(&rule.severity),
                    file_path: file_path.to_owned(),
                    line: idx.saturating_add(1),
                    matched_pattern: rule.match_pattern.clone(),
                    replacement_hint: rule.replacement_hint.clone(),
                    rationale: rule.rationale.clone(),
                },
            );
        }
    }
}

fn eval_weaker_drift_rule(
    rule: &CompiledGuardRule,
    file_path: &str,
    views: &mut LazyViews<'_>,
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
) {
    if !views.is_rs {
        return;
    }
    let canonical_fn = rule
        .canonical_fn
        .as_deref()
        .unwrap_or(rule.match_pattern.as_str());
    if canonical_fn.is_empty() || rule.required_guard_tokens.is_empty() {
        return;
    }
    let sanitized = views.rust_no_tests();
    for (line_no, body_text) in find_rust_fn_bodies(sanitized, canonical_fn) {
        let missing: Vec<&str> = rule
            .required_guard_tokens
            .iter()
            .map(String::as_str)
            .filter(|token| !token.is_empty() && !body_text.contains(*token))
            .collect();
        if missing.is_empty() {
            continue;
        }
        let missing_joined = missing.join(", ");
        let hint = rule.replacement_hint.clone().or_else(|| {
            Some(format!(
                "Ensure `{canonical_fn}` includes required guard token(s): {missing_joined}"
            ))
        });
        push_unique_violation(
            violations,
            seen,
            MnemeGuardViolation {
                rule_id: rule.rule_id.clone(),
                rule_blake3: rule.rule_blake3.clone(),
                kind: rule.kind.clone(),
                severity: normalize_severity(&rule.severity),
                file_path: file_path.to_owned(),
                line: line_no,
                matched_pattern: format!(
                    "fn {canonical_fn} missing guard token(s): {missing_joined}"
                ),
                replacement_hint: hint,
                rationale: rule.rationale.clone(),
            },
        );
    }
}

fn eval_kamacite_contract_rule(
    rule: &CompiledGuardRule,
    file_path: &str,
    views: &mut LazyViews<'_>,
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
) {
    if !views.is_ncl {
        return;
    }
    let contract_name = rule
        .contract_name
        .as_deref()
        .unwrap_or(rule.match_pattern.as_str());
    if contract_name.is_empty() {
        return;
    }
    let sanitized = views.nickel();
    for (line_no, block) in find_nickel_contract_blocks(sanitized, contract_name) {
        let failures = evaluate_nickel_contract_constraints(
            contract_name,
            &block,
            rule.min_len,
            rule.max_len,
            rule.required_substring.as_deref(),
        );
        if failures.is_empty() {
            continue;
        }
        let failure_summary = failures.join("; ");
        let hint = rule.replacement_hint.clone().or_else(|| {
            Some(format!(
                "Tighten Nickel contract `{contract_name}`: {failure_summary}"
            ))
        });
        push_unique_violation(
            violations,
            seen,
            MnemeGuardViolation {
                rule_id: rule.rule_id.clone(),
                rule_blake3: rule.rule_blake3.clone(),
                kind: rule.kind.clone(),
                severity: normalize_severity(&rule.severity),
                file_path: file_path.to_owned(),
                line: line_no,
                matched_pattern: failure_summary,
                replacement_hint: hint,
                rationale: rule.rationale.clone(),
            },
        );
    }
}

fn normalize_severity(raw: &str) -> String {
    if raw.trim().eq_ignore_ascii_case("warning") {
        "warning".to_owned()
    } else {
        "error".to_owned()
    }
}

fn normalize_rel_path(raw: &str) -> &str {
    let trimmed = raw.trim();
    trimmed.strip_prefix("./").unwrap_or(trimmed)
}

fn has_ascii_ext(path: &str, ext: &str) -> bool {
    if path.len() < ext.len() {
        return false;
    }
    let split_at = path.len().saturating_sub(ext.len());
    path.get(split_at..)
        .is_some_and(|suffix| suffix.eq_ignore_ascii_case(ext))
}

fn push_unique_violation(
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
    violation: MnemeGuardViolation,
) {
    let key = (
        violation.file_path.clone(),
        violation.line,
        violation.rule_id.clone(),
        violation.rule_blake3.clone(),
    );
    if seen.insert(key) {
        violations.push(violation);
    }
}

/// Pure, bounded glob matcher supporting `*`, `?`, and `**` path-segment wildcards.
#[must_use]
pub fn matches_scope_glob(path: &str, glob: &str) -> bool {
    let norm_path = normalize_rel_path(path).trim_start_matches('/');
    let norm_glob = normalize_rel_path(glob).trim_start_matches('/');
    if norm_glob.is_empty() {
        return true;
    }
    if !norm_glob.contains('/') {
        let base = norm_path.rsplit('/').next().unwrap_or(norm_path);
        return match_single_segment(base.as_bytes(), norm_glob.as_bytes())
            || match_single_segment(norm_path.as_bytes(), norm_glob.as_bytes());
    }
    let path_segs: Vec<&str> = norm_path.split('/').filter(|seg| !seg.is_empty()).collect();
    let glob_segs: Vec<&str> = norm_glob.split('/').filter(|seg| !seg.is_empty()).collect();
    match_segments(&path_segs, &glob_segs)
}

fn match_segments(path_segs: &[&str], glob_segs: &[&str]) -> bool {
    let (mut pi, mut gi) = (0usize, 0usize);
    let mut star_gi: Option<usize> = None;
    let mut star_pi = 0usize;

    while pi < path_segs.len() {
        let Some(&p_seg) = path_segs.get(pi) else {
            break;
        };
        if let Some(&g_seg) = glob_segs.get(gi) {
            if g_seg == "**" {
                star_gi = Some(gi);
                star_pi = pi;
                gi = gi.saturating_add(1);
                continue;
            }
            if match_single_segment(p_seg.as_bytes(), g_seg.as_bytes()) {
                pi = pi.saturating_add(1);
                gi = gi.saturating_add(1);
                continue;
            }
        }
        if let Some(saved_gi) = star_gi {
            star_pi = star_pi.saturating_add(1);
            pi = star_pi;
            gi = saved_gi.saturating_add(1);
        } else {
            return false;
        }
    }
    while glob_segs.get(gi).is_some_and(|seg| *seg == "**") {
        gi = gi.saturating_add(1);
    }
    gi == glob_segs.len()
}

fn match_single_segment(text: &[u8], pattern: &[u8]) -> bool {
    let (mut ti, mut pi) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < text.len() {
        let Some(&tb) = text.get(ti) else {
            break;
        };
        if let Some(&pb) = pattern.get(pi) {
            if pb == b'*' {
                star_pi = Some(pi);
                star_ti = ti;
                pi = pi.saturating_add(1);
                continue;
            }
            if pb == b'?' || pb == tb {
                ti = ti.saturating_add(1);
                pi = pi.saturating_add(1);
                continue;
            }
        }
        if let Some(saved_pi) = star_pi {
            star_ti = star_ti.saturating_add(1);
            ti = star_ti;
            pi = saved_pi.saturating_add(1);
        } else {
            return false;
        }
    }
    while pattern.get(pi).is_some_and(|byte| *byte == b'*') {
        pi = pi.saturating_add(1);
    }
    pi == pattern.len()
}

fn sanitize_rust_source(source: &str, strip_cfg_test: bool) -> String {
    let no_comments = strip_rust_comments(source);
    if strip_cfg_test {
        strip_rust_cfg_test_blocks(&no_comments)
    } else {
        no_comments
    }
}

fn try_copy_char_literal(bytes: &[u8], idx: usize, out: &mut Vec<u8>) -> Option<usize> {
    let next = bytes.get(idx.saturating_add(1)).copied();
    if next == Some(b'\\') {
        let mut end = idx.saturating_add(2);
        while end < bytes.len()
            && end < idx.saturating_add(12)
            && bytes.get(end).copied() != Some(b'\'')
            && bytes.get(end).copied() != Some(b'\n')
        {
            end = end.saturating_add(1);
        }
        if bytes.get(end).copied() == Some(b'\'')
            && let Some(slice) = bytes.get(idx..=end)
        {
            out.extend_from_slice(slice);
            return Some(end.saturating_add(1));
        }
    } else if bytes.get(idx.saturating_add(2)).copied() == Some(b'\'')
        && next != Some(b'\n')
        && let Some(slice) = bytes.get(idx..=idx.saturating_add(2))
    {
        out.extend_from_slice(slice);
        return Some(idx.saturating_add(3));
    }
    None
}

fn step_block_comment(
    bytes: &[u8],
    idx: usize,
    block_depth: &mut usize,
    out: &mut Vec<u8>,
) -> usize {
    let b = bytes.get(idx).copied().unwrap_or(b' ');
    let next = bytes.get(idx.saturating_add(1)).copied();
    if b == b'/' && next == Some(b'*') {
        *block_depth = block_depth.saturating_add(1);
        out.extend_from_slice(b"  ");
        return idx.saturating_add(2);
    }
    if b == b'*' && next == Some(b'/') {
        *block_depth = block_depth.saturating_sub(1);
        out.extend_from_slice(b"  ");
        return idx.saturating_add(2);
    }
    out.push(if b == b'\n' { b'\n' } else { b' ' });
    idx.saturating_add(1)
}

fn strip_rust_comments(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut idx = 0usize;
    let mut block_depth = 0usize;
    let mut in_line_comment = false;
    let mut in_string = false;
    let mut escape_next = false;

    while let Some(&b) = bytes.get(idx) {
        if in_line_comment {
            if b == b'\n' {
                in_line_comment = false;
                out.push(b'\n');
            } else {
                out.push(b' ');
            }
            idx = idx.saturating_add(1);
            continue;
        }
        if block_depth > 0 {
            idx = step_block_comment(bytes, idx, &mut block_depth, &mut out);
            continue;
        }
        if in_string {
            out.push(b);
            advance_string_state(b, &mut in_string, &mut escape_next);
            idx = idx.saturating_add(1);
            continue;
        }
        let next = bytes.get(idx.saturating_add(1)).copied();
        if b == b'/' && next == Some(b'/') {
            in_line_comment = true;
            out.extend_from_slice(b"  ");
            idx = idx.saturating_add(2);
        } else if b == b'/' && next == Some(b'*') {
            block_depth = 1;
            out.extend_from_slice(b"  ");
            idx = idx.saturating_add(2);
        } else if b == b'"' {
            in_string = true;
            out.push(b);
            idx = idx.saturating_add(1);
        } else if b == b'\''
            && let Some(next_idx) = try_copy_char_literal(bytes, idx, &mut out)
        {
            idx = next_idx;
        } else {
            out.push(b);
            idx = idx.saturating_add(1);
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| source.to_owned())
}

fn advance_string_state(b: u8, in_string: &mut bool, escape_next: &mut bool) {
    if *escape_next {
        *escape_next = false;
    } else if b == b'\\' {
        *escape_next = true;
    } else if b == b'"' {
        *in_string = false;
    }
}

fn strip_rust_cfg_test_blocks(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = bytes.to_vec();
    let mut idx = 0usize;
    let mut in_string = false;
    let mut escape_next = false;

    while let Some(&b) = bytes.get(idx) {
        if in_string {
            advance_string_state(b, &mut in_string, &mut escape_next);
            idx = idx.saturating_add(1);
            continue;
        }
        if b == b'"' {
            in_string = true;
            idx = idx.saturating_add(1);
            continue;
        }
        if b == b'#'
            && let Some(attr_end) = match_cfg_test_attr(bytes, idx)
        {
            let block_end = find_item_end(bytes, attr_end);
            for slot in out.iter_mut().take(block_end).skip(idx) {
                if *slot != b'\n' {
                    *slot = b' ';
                }
            }
            idx = block_end;
            continue;
        }
        idx = idx.saturating_add(1);
    }
    String::from_utf8(out).unwrap_or_else(|_| source.to_owned())
}

fn match_cfg_test_attr(bytes: &[u8], start: usize) -> Option<usize> {
    if bytes.get(start).copied() != Some(b'#') {
        return None;
    }
    let mut idx = start.saturating_add(1);
    while bytes.get(idx).is_some_and(u8::is_ascii_whitespace) {
        idx = idx.saturating_add(1);
    }
    if bytes.get(idx).copied() != Some(b'[') {
        return None;
    }
    let mut depth = 1usize;
    let mut end = idx.saturating_add(1);
    while end < bytes.len() && depth > 0 {
        match bytes.get(end).copied() {
            Some(b'[') => depth = depth.saturating_add(1),
            Some(b']') => depth = depth.saturating_sub(1),
            _ => {}
        }
        end = end.saturating_add(1);
    }
    if depth != 0 {
        return None;
    }
    let inner = bytes.get(idx.saturating_add(1)..end.saturating_sub(1))?;
    let compact: Vec<u8> = inner
        .iter()
        .copied()
        .filter(|byte| !byte.is_ascii_whitespace())
        .collect();
    (compact == b"cfg(test)").then_some(end)
}

fn find_item_end(bytes: &[u8], start: usize) -> usize {
    let mut idx = start;
    let mut in_string = false;
    let mut escape_next = false;
    let mut brace_depth = 0usize;
    let mut saw_brace = false;

    while let Some(&b) = bytes.get(idx) {
        if in_string {
            advance_string_state(b, &mut in_string, &mut escape_next);
            idx = idx.saturating_add(1);
            continue;
        }
        if b == b'"' {
            in_string = true;
        } else if b == b'{' {
            brace_depth = brace_depth.saturating_add(1);
            saw_brace = true;
        } else if b == b'}' && saw_brace {
            brace_depth = brace_depth.saturating_sub(1);
            if brace_depth == 0 {
                return idx.saturating_add(1);
            }
        } else if b == b';' && !saw_brace {
            return idx.saturating_add(1);
        }
        idx = idx.saturating_add(1);
    }
    bytes.len()
}

fn sanitize_nickel_source(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut idx = 0usize;
    let mut in_comment = false;
    let mut in_string = false;
    let mut escape_next = false;

    while let Some(&b) = bytes.get(idx) {
        if in_comment {
            if b == b'\n' {
                in_comment = false;
                out.push(b'\n');
            } else {
                out.push(b' ');
            }
        } else if in_string {
            out.push(b);
            advance_string_state(b, &mut in_string, &mut escape_next);
        } else if b == b'"' {
            in_string = true;
            out.push(b);
        } else if b == b'#' {
            in_comment = true;
            out.push(b' ');
        } else {
            out.push(b);
        }
        idx = idx.saturating_add(1);
    }
    String::from_utf8(out).unwrap_or_else(|_| source.to_owned())
}

fn find_rust_fn_bodies<'a>(source: &'a str, canonical_fn: &str) -> Vec<(usize, &'a str)> {
    let bytes = source.as_bytes();
    let needle = canonical_fn.as_bytes();
    let mut results = Vec::new();
    let mut idx = 0usize;
    let mut line_no = 1usize;
    let mut in_string = false;
    let mut escape_next = false;

    while let Some(&b) = bytes.get(idx) {
        if b == b'\n' {
            line_no = line_no.saturating_add(1);
        }
        if in_string {
            advance_string_state(b, &mut in_string, &mut escape_next);
            idx = idx.saturating_add(1);
            continue;
        }
        if b == b'"' {
            in_string = true;
            idx = idx.saturating_add(1);
            continue;
        }
        if let Some(body) = match_rust_fn_at(source, bytes, idx, needle) {
            results.push((line_no, body));
        }
        idx = idx.saturating_add(1);
    }
    results
}

fn match_rust_fn_at<'a>(
    source: &'a str,
    bytes: &[u8],
    idx: usize,
    needle: &[u8],
) -> Option<&'a str> {
    let prev_ok = idx == 0
        || bytes
            .get(idx.saturating_sub(1))
            .is_none_or(|prev| !(prev.is_ascii_alphanumeric() || *prev == b'_'));
    if !prev_ok
        || bytes.get(idx..idx.saturating_add(2)) != Some(b"fn")
        || !bytes
            .get(idx.saturating_add(2))
            .is_some_and(u8::is_ascii_whitespace)
    {
        return None;
    }
    let mut cursor = idx.saturating_add(2);
    while bytes.get(cursor).is_some_and(u8::is_ascii_whitespace) {
        cursor = cursor.saturating_add(1);
    }
    let name_end = cursor.saturating_add(needle.len());
    let after_ok = bytes
        .get(name_end)
        .is_none_or(|after| !(after.is_ascii_alphanumeric() || *after == b'_'));
    if bytes.get(cursor..name_end) != Some(needle) || !after_ok {
        return None;
    }
    let end = find_item_end(bytes, name_end);
    let body = source.get(idx..end)?;
    body.contains('{').then_some(body)
}

fn find_nickel_contract_blocks(source: &str, contract_name: &str) -> Vec<(usize, String)> {
    let lines: Vec<&str> = source.lines().collect();
    let mut results = Vec::new();
    let mut idx = 0usize;

    while let Some(&line) = lines.get(idx) {
        if !is_nickel_binding_line(line, contract_name) {
            idx = idx.saturating_add(1);
            continue;
        }
        let (block, next_idx) = collect_nickel_block(&lines, idx, line);
        results.push((idx.saturating_add(1), block));
        idx = next_idx;
    }
    results
}

fn collect_nickel_block(lines: &[&str], idx: usize, first_line: &str) -> (String, usize) {
    let mut block = String::from(first_line);
    let mut paren = count_net_delims(first_line, b'(', b')');
    let mut brace = count_net_delims(first_line, b'{', b'}');
    let mut bracket = count_net_delims(first_line, b'[', b']');
    let start_indent = leading_spaces(first_line);
    let mut scan = idx.saturating_add(1);

    while let Some(&next_line) = lines.get(scan) {
        let trimmed = next_line.trim();
        let balanced = paren <= 0 && brace <= 0 && bracket <= 0;
        if balanced
            && (trimmed.is_empty()
                || trimmed == "in"
                || trimmed.starts_with("in ")
                || trimmed == "}"
                || trimmed == "},"
                || (leading_spaces(next_line) <= start_indent
                    && looks_like_nickel_binding_start(trimmed))
                || block.trim_end().ends_with(','))
        {
            break;
        }
        block.push('\n');
        block.push_str(next_line);
        paren = paren.saturating_add(count_net_delims(next_line, b'(', b')'));
        brace = brace.saturating_add(count_net_delims(next_line, b'{', b'}'));
        bracket = bracket.saturating_add(count_net_delims(next_line, b'[', b']'));
        scan = scan.saturating_add(1);
    }
    (block, scan)
}

fn is_nickel_binding_line(line: &str, name: &str) -> bool {
    let trimmed = line.trim();
    let rest = trimmed
        .strip_prefix("let ")
        .map(str::trim_start)
        .unwrap_or(trimmed);
    let Some(after_name) = rest.strip_prefix(name) else {
        return false;
    };
    if after_name
        .as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return false;
    }
    let after_ws = after_name.trim_start();
    after_ws.starts_with('=') || after_ws.starts_with('|')
}

fn looks_like_nickel_binding_start(trimmed: &str) -> bool {
    if trimmed.starts_with("let ") {
        return true;
    }
    let bytes = trimmed.as_bytes();
    let mut pos = 0usize;
    while bytes
        .get(pos)
        .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'-')
    {
        pos = pos.saturating_add(1);
    }
    if pos == 0 {
        return false;
    }
    let rest = trimmed.get(pos..).unwrap_or("").trim_start();
    rest.starts_with('=') || rest.starts_with('|')
}

fn leading_spaces(line: &str) -> usize {
    line.bytes()
        .take_while(|b| *b == b' ' || *b == b'\t')
        .count()
}

fn count_net_delims(line: &str, open: u8, close: u8) -> isize {
    let mut net = 0isize;
    let mut in_string = false;
    let mut escape_next = false;
    for b in line.bytes() {
        if in_string {
            advance_string_state(b, &mut in_string, &mut escape_next);
        } else if b == b'"' {
            in_string = true;
        } else if b == open {
            net = net.saturating_add(1);
        } else if b == close {
            net = net.saturating_sub(1);
        }
    }
    net
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BoundOp {
    Eq,
    Ge,
    Gt,
    Le,
    Lt,
}

fn evaluate_nickel_contract_constraints(
    contract_name: &str,
    block: &str,
    min_len: Option<usize>,
    max_len: Option<usize>,
    required_substring: Option<&str>,
) -> Vec<String> {
    let mut failures = Vec::new();
    if let Some(sub) = required_substring
        && !sub.is_empty()
        && !block.contains(sub)
    {
        failures.push(format!(
            "contract `{contract_name}` missing required substring `{sub}`"
        ));
    }

    let bounds = extract_numeric_comparisons(block);
    if let Some(min) = min_len {
        let has_valid_min = bounds.iter().any(|(op, val)| match op {
            BoundOp::Eq | BoundOp::Ge => *val >= min,
            BoundOp::Gt => val.saturating_add(1) >= min,
            BoundOp::Le | BoundOp::Lt => false,
        });
        let has_weaker_eq = bounds
            .iter()
            .any(|(op, val)| matches!(op, BoundOp::Eq) && *val < min);
        if !has_valid_min || has_weaker_eq {
            failures.push(format!(
                "contract `{contract_name}` does not enforce min_len >= {min}"
            ));
        }
    }
    if let Some(max) = max_len {
        let has_valid_max = bounds.iter().any(|(op, val)| match op {
            BoundOp::Eq | BoundOp::Le => *val <= max,
            BoundOp::Lt => val.saturating_sub(1) <= max,
            BoundOp::Ge | BoundOp::Gt => false,
        });
        let has_weaker_eq = bounds
            .iter()
            .any(|(op, val)| matches!(op, BoundOp::Eq) && *val > max);
        if !has_valid_max || has_weaker_eq {
            failures.push(format!(
                "contract `{contract_name}` does not enforce max_len <= {max}"
            ));
        }
    }
    failures
}

fn extract_numeric_comparisons(text: &str) -> Vec<(BoundOp, usize)> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut idx = 0usize;
    let mut in_string = false;
    let mut escape_next = false;

    while let Some(&b) = bytes.get(idx) {
        if in_string {
            advance_string_state(b, &mut in_string, &mut escape_next);
            idx = idx.saturating_add(1);
            continue;
        }
        if b == b'"' {
            in_string = true;
            idx = idx.saturating_add(1);
            continue;
        }
        let (op, step) = match_bound_op(bytes, idx, b);
        if let Some(bound_op) = op {
            let mut cursor = idx.saturating_add(step);
            while bytes.get(cursor).is_some_and(u8::is_ascii_whitespace) {
                cursor = cursor.saturating_add(1);
            }
            let num_start = cursor;
            while bytes.get(cursor).is_some_and(u8::is_ascii_digit) {
                cursor = cursor.saturating_add(1);
            }
            if cursor > num_start
                && let Some(num_str) = text.get(num_start..cursor)
                && let Ok(val) = num_str.parse::<usize>()
            {
                out.push((bound_op, val));
                idx = cursor;
                continue;
            }
        }
        idx = idx.saturating_add(step);
    }
    out
}

fn match_bound_op(bytes: &[u8], idx: usize, b: u8) -> (Option<BoundOp>, usize) {
    let next = bytes.get(idx.saturating_add(1)).copied();
    match (b, next) {
        (b'=', Some(b'=')) => (Some(BoundOp::Eq), 2),
        (b'>', Some(b'=')) => (Some(BoundOp::Ge), 2),
        (b'<', Some(b'=')) => (Some(BoundOp::Le), 2),
        (b'>', _) if idx > 0 && bytes.get(idx.saturating_sub(1)).copied() == Some(b'=') => {
            (None, 1)
        }
        (b'>', _) => (Some(BoundOp::Gt), 1),
        (b'<', _) => (Some(BoundOp::Lt), 1),
        _ => (None, 1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_real_mneme_compiled_guards_v1_schema_and_rejects_wrong_schema() {
        let json = r#"{
            "schema": "mneme-compiled-guards.v1",
            "compiled_blake3": "cfd096a6cca94334c074ec2042f9ba930b4bda3c2fd01d95755c4f4025a04135",
            "source_playbook_entries": 1,
            "rules": [
                {
                    "rule_id": "legacy.semantic_drift.blake3_hex",
                    "rule_blake3": "9685af884bd6daa7f4067875ce4f21d0fa19dac4a915bee6227af748e2788736",
                    "kind": "forbidden_call_pattern",
                    "match_pattern": "blake3_hex: String",
                    "scope_glob": "crates/noble-lower/src/aarch64_lower.rs",
                    "replacement_hint": "blake3_hex: Blake3Hex",
                    "severity": "warning",
                    "rationale": "Avoid raw String on domain boundary"
                }
            ]
        }"#;
        let pack = parse_mneme_compiled_guards_json(json).expect("valid pack");
        assert_eq!(pack.rules.len(), 1);
        assert_eq!(pack.rules[0].severity, "warning");

        let bad_schema = r#"{"schema": "mneme-compiled-guards.v99", "rules": []}"#;
        let err = parse_mneme_compiled_guards_json(bad_schema).expect_err("wrong schema must fail");
        assert!(err.contains("mneme-compiled-guards.v1"), "got: {err}");
    }

    #[test]
    fn evaluates_forbidden_pattern_respecting_scope_comments_and_cfg_test() {
        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "ban.raw_command",
                        "rule_blake3": "aaaa",
                        "kind": "forbidden_call_pattern",
                        "match_pattern": "Command::new(\"sh\")",
                        "scope_glob": "crates/**/src/*.rs",
                        "replacement_hint": "Use typed SafeExecutable",
                        "severity": "error",
                        "rationale": "Prevent shell injection"
                    }
                ]
            }"#,
        )
        .expect("parse pack");

        let src = "\
// Command::new(\"sh\") in comment must be ignored
pub fn ok() {
    let _ = Command::new(\"sh\");
}

#[cfg(test)]
mod tests {
    #[test]
    fn t() {
        let _ = Command::new(\"sh\");
    }
}
";
        let hits = evaluate_compiled_mneme_guards(&pack, "crates/demo/src/lib.rs", src);
        assert_eq!(hits.len(), 1, "expected only non-comment non-test hit: {hits:?}");
        assert_eq!(hits[0].line, 3);
        assert!(hits[0].is_error());
        assert_eq!(
            hits[0].replacement_hint.as_deref(),
            Some("Use typed SafeExecutable")
        );

        let outside_scope = evaluate_compiled_mneme_guards(&pack, "tools/script.rs", src);
        assert!(outside_scope.is_empty(), "outside scope_glob must not fire");
    }

    #[test]
    fn evaluates_vein_weaker_drift_and_kamacite_contract_rules() {
        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "drift.blake3_lower",
                        "rule_blake3": "bbbb",
                        "kind": "vein_weaker_drift_rule",
                        "canonical_fn": "is_blake3_hex",
                        "required_guard_tokens": ["64", "is_ascii_lowercase"],
                        "severity": "error",
                        "rationale": "Require lowercase 64-hex"
                    },
                    {
                        "rule_id": "ncl.blake3_len",
                        "rule_blake3": "cccc",
                        "kind": "kamacite_contract_tightening",
                        "contract_name": "Blake3Hex",
                        "min_len": 64,
                        "max_len": 64,
                        "required_substring": "is_match",
                        "severity": "error",
                        "rationale": "Tighten Blake3Hex Nickel contract"
                    }
                ]
            }"#,
        )
        .expect("parse pack");

        let bad_rs = "pub fn is_blake3_hex(s: &str) -> bool { s.len() == 64 }\n";
        let rs_hits = evaluate_compiled_mneme_guards(&pack, "src/id.rs", bad_rs);
        assert_eq!(rs_hits.len(), 1, "{rs_hits:?}");
        assert!(rs_hits[0].matched_pattern.contains("is_ascii_lowercase"));

        let good_rs = "pub fn is_blake3_hex(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_lowercase()) }\n";
        assert!(evaluate_compiled_mneme_guards(&pack, "src/id.rs", good_rs).is_empty());

        let bad_ncl = "let Blake3Hex = fun label value => std.string.length value >= 8 in\nBlake3Hex\n";
        let ncl_hits = evaluate_compiled_mneme_guards(&pack, "contracts/id.ncl", bad_ncl);
        assert_eq!(ncl_hits.len(), 1, "{ncl_hits:?}");
        assert!(ncl_hits[0].matched_pattern.contains("min_len >= 64"));
    }

    #[test]
    fn matches_scope_glob_wildcards() {
        assert!(matches_scope_glob("crates/a/b/src/lib.rs", "crates/**/src/*.rs"));
        assert!(matches_scope_glob("./src/lib.rs", "**/*.rs"));
        assert!(matches_scope_glob("src/lib.rs", "*.rs"));
        assert!(!matches_scope_glob("src/lib.ncl", "**/*.rs"));
    }
}
