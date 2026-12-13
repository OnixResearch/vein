//! Near-clone divergence explainer.
//!
//! Turns an opaque `NearClone (J=0.74)` score into the exact lines where two
//! matched units diverge. Lines are compared by their token rendering (so
//! whitespace, indentation, and comments never count as divergence) with a
//! deterministic line-level LCS; each differing hunk is classified from its
//! `proc_macro2` tokens.

use std::collections::BTreeMap;
use std::str::FromStr;

use proc_macro2::{Delimiter, TokenStream, TokenTree};

use crate::index::CodeUnitRef;
use crate::lang::SourceLanguage;

/// Maximum number of hunks kept in a report (the summary still counts all).
pub const MAX_HUNKS: usize = 12;

/// Above this many LCS cells the changed middle is reported as one hunk.
const MAX_LCS_CELLS: usize = 4_000_000;

/// Maximum characters kept per snippet.
const MAX_SNIPPET_CHARS: usize = 200;

/// One aligned pair of diverging source fragments.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DivergenceHunk {
    /// First left line of the hunk; for an insertion on the right, the left line
    /// the insertion precedes (or the last left line).
    pub left_line: usize,
    /// First right line of the hunk; for a deletion, the analogous anchor line.
    pub right_line: usize,
    /// Trimmed left lines joined by `\n` (empty for an insertion).
    pub left_snippet: String,
    /// Trimmed right lines joined by `\n` (empty for a deletion).
    pub right_snippet: String,
    pub kind: DivergenceKind,
}

/// What differs inside one hunk.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DivergenceKind {
    /// Tokens are identical except for literal values.
    LiteralDiff,
    /// Identifiers, called functions/methods, or operators differ.
    IdentifierOrCallDiff,
    /// Control-flow keywords (`if`, `match`, `for`, `return`, `break`, `?`, ...) differ.
    ControlFlowDiff,
    /// Lines present on one side only.
    InsertedOrDeleted,
}

/// Side-by-side divergence diagnostics for one matched pair of units.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct DivergenceReport {
    /// Non-blank code lines aligned identically on both sides.
    pub shared_lines: usize,
    /// At most [`MAX_HUNKS`] hunks, in source order.
    pub differing_hunks: Vec<DivergenceHunk>,
    /// One-line summary, e.g. `"2 literal diffs, 1 call diff across 18 shared lines"`.
    pub summary: String,
}

/// Explain how `left` (a unit of `left_source`) diverges from `right` (a unit of
/// `right_source`).
///
/// Returns `None` if either unit's line range does not intersect its source
/// (`start_line` of 0, past the end, or after `end_line`); an `end_line` past the
/// end of the source is clamped.
pub fn explain_divergence(
    left_source: &str,
    left: &CodeUnitRef,
    right_source: &str,
    right: &CodeUnitRef,
) -> Option<DivergenceReport> {
    let left_lang = SourceLanguage::from_path(&left.path);
    let right_lang = SourceLanguage::from_path(&right.path);
    let left_lines = code_lines(left_source, left.start_line, left.end_line, left_lang)?;
    let right_lines = code_lines(right_source, right.start_line, right.end_line, right_lang)?;
    let (shared_lines, regions) = diff_regions(&left_lines, &right_lines);

    let mut hunks = Vec::new();
    for region in &regions {
        region_hunks(region, &left_lines, &right_lines, &mut hunks);
    }
    let summary = summarize(&hunks, shared_lines);
    hunks.truncate(MAX_HUNKS);
    Some(DivergenceReport {
        shared_lines,
        differing_hunks: hunks,
        summary,
    })
}

// ---------------------------------------------------------------------------
// Lines
// ---------------------------------------------------------------------------

/// One non-blank source line with its tokens.
struct CodeLine<'a> {
    number: usize,
    text: &'a str,
    tokens: Vec<Tok>,
    /// Token rendering used as the comparison key.
    key: String,
}

/// Lines `start..=end` (1-based, `end` clamped) that carry at least one token.
fn code_lines(
    source: &str,
    start: usize,
    end: usize,
    lang: Option<SourceLanguage>,
) -> Option<Vec<CodeLine<'_>>> {
    let total = source.lines().count();
    if start == 0 || start > total || end < start {
        return None;
    }
    let end = end.min(total);
    let lines = source
        .lines()
        .enumerate()
        .skip(start - 1)
        .take(end - start + 1)
        .filter_map(|(idx, raw)| {
            let tokens = tokenize_for_language(raw, lang);
            if tokens.is_empty() {
                return None;
            }
            let key = tokens.iter().map(Tok::render).collect::<Vec<_>>().join(" ");
            Some(CodeLine {
                number: idx + 1,
                text: raw.trim(),
                tokens,
                key,
            })
        })
        .collect();
    Some(lines)
}

// ---------------------------------------------------------------------------
// Line-level LCS
// ---------------------------------------------------------------------------

/// A maximal run of unaligned lines: `left[l0..l1]` replaced by `right[r0..r1]`.
struct Region {
    l0: usize,
    l1: usize,
    r0: usize,
    r1: usize,
}

/// Count aligned lines and collect the unaligned regions between them.
fn diff_regions(left: &[CodeLine<'_>], right: &[CodeLine<'_>]) -> (usize, Vec<Region>) {
    let prefix = left
        .iter()
        .zip(right)
        .take_while(|(a, b)| a.key == b.key)
        .count();
    let suffix = left[prefix..]
        .iter()
        .rev()
        .zip(right[prefix..].iter().rev())
        .take_while(|(a, b)| a.key == b.key)
        .count();
    let (l_end, r_end) = (left.len() - suffix, right.len() - suffix);
    let mid_left = &left[prefix..l_end];
    let mid_right = &right[prefix..r_end];

    let pairs = if !mid_left.is_empty()
        && !mid_right.is_empty()
        && mid_left.len().saturating_mul(mid_right.len()) <= MAX_LCS_CELLS
    {
        lcs_pairs(mid_left, mid_right)
    } else {
        Vec::new()
    };

    let mut regions = Vec::new();
    let (mut li, mut ri) = (prefix, prefix);
    let anchors = pairs
        .iter()
        .map(|&(l, r)| (l + prefix, r + prefix))
        .chain(std::iter::once((l_end, r_end)));
    for (l, r) in anchors {
        if l > li || r > ri {
            regions.push(Region {
                l0: li,
                l1: l,
                r0: ri,
                r1: r,
            });
        }
        (li, ri) = (l + 1, r + 1);
    }
    (prefix + suffix + pairs.len(), regions)
}

/// Index pairs of one longest common subsequence of line keys, in order. Ties
/// prefer advancing the left side, so the result is deterministic.
fn lcs_pairs(left: &[CodeLine<'_>], right: &[CodeLine<'_>]) -> Vec<(usize, usize)> {
    let (n, m) = (left.len(), right.len());
    let width = m + 1;
    // table[i * width + j] = LCS length of left[i..] and right[j..].
    let mut table = vec![0u32; (n + 1) * width];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            table[i * width + j] = if left[i].key == right[j].key {
                table[(i + 1) * width + j + 1] + 1
            } else {
                table[(i + 1) * width + j].max(table[i * width + j + 1])
            };
        }
    }
    let mut pairs = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < n && j < m {
        if left[i].key == right[j].key {
            pairs.push((i, j));
            i += 1;
            j += 1;
        } else if table[(i + 1) * width + j] >= table[i * width + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    pairs
}

// ---------------------------------------------------------------------------
// Hunks
// ---------------------------------------------------------------------------

/// Equal-height regions pair up line by line; others form a single hunk.
fn region_hunks(
    region: &Region,
    left: &[CodeLine<'_>],
    right: &[CodeLine<'_>],
    out: &mut Vec<DivergenceHunk>,
) {
    let l = &left[region.l0..region.l1];
    let r = &right[region.r0..region.r1];
    if l.len() == r.len() {
        for (a, b) in l.iter().zip(r) {
            out.push(DivergenceHunk {
                left_line: a.number,
                right_line: b.number,
                left_snippet: snippet(std::slice::from_ref(a)),
                right_snippet: snippet(std::slice::from_ref(b)),
                kind: classify(&a.tokens, &b.tokens),
            });
        }
        return;
    }
    let kind = if l.is_empty() || r.is_empty() {
        DivergenceKind::InsertedOrDeleted
    } else {
        let lt: Vec<Tok> = l
            .iter()
            .flat_map(|line| line.tokens.iter().cloned())
            .collect();
        let rt: Vec<Tok> = r
            .iter()
            .flat_map(|line| line.tokens.iter().cloned())
            .collect();
        classify(&lt, &rt)
    };
    out.push(DivergenceHunk {
        left_line: anchor_line(left, region.l0),
        right_line: anchor_line(right, region.r0),
        left_snippet: snippet(l),
        right_snippet: snippet(r),
        kind,
    });
}

/// Line number at index `idx`, or of the last line when `idx` is past the end.
fn anchor_line(lines: &[CodeLine<'_>], idx: usize) -> usize {
    lines
        .get(idx)
        .or_else(|| lines.last())
        .map_or(0, |line| line.number)
}

fn snippet(lines: &[CodeLine<'_>]) -> String {
    let joined = lines
        .iter()
        .map(|line| line.text)
        .collect::<Vec<_>>()
        .join("\n");
    if joined.chars().count() <= MAX_SNIPPET_CHARS {
        return joined;
    }
    let mut cut: String = joined.chars().take(MAX_SNIPPET_CHARS).collect();
    cut.push('…');
    cut
}

const CONTROL_FLOW: &[&str] = &[
    "if",
    "else",
    "match",
    "for",
    "while",
    "loop",
    "return",
    "break",
    "continue",
    "?",
    // Lean 4 control flow & proof tactics
    "then",
    "by",
    "by_cases",
    "cases",
    "induction",
    "rcases",
    "omega",
    "simp",
    "rw",
    "exact",
    "apply",
    "do",
];

fn classify(left: &[Tok], right: &[Tok]) -> DivergenceKind {
    if left.is_empty() || right.is_empty() {
        return DivergenceKind::InsertedOrDeleted;
    }
    let literal_only = left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(a, b)| a == b || (a.is_literal() && b.is_literal()));
    if literal_only {
        return DivergenceKind::LiteralDiff;
    }
    if control_flow_counts(left) != control_flow_counts(right) {
        return DivergenceKind::ControlFlowDiff;
    }
    DivergenceKind::IdentifierOrCallDiff
}

fn control_flow_counts(tokens: &[Tok]) -> BTreeMap<&str, usize> {
    let mut counts = BTreeMap::new();
    for tok in tokens {
        let text = match tok {
            Tok::Ident(s) => s.as_str(),
            Tok::Punct('?') => "?",
            _ => continue,
        };
        if CONTROL_FLOW.contains(&text) {
            *counts.entry(text).or_insert(0) += 1;
        }
    }
    counts
}

fn summarize(hunks: &[DivergenceHunk], shared_lines: usize) -> String {
    let shared = plural(shared_lines, "shared line", "shared lines");
    if hunks.is_empty() {
        return format!("no divergence across {shared}");
    }
    let kinds = [
        (DivergenceKind::LiteralDiff, "literal diff", "literal diffs"),
        (
            DivergenceKind::IdentifierOrCallDiff,
            "call diff",
            "call diffs",
        ),
        (
            DivergenceKind::ControlFlowDiff,
            "control-flow diff",
            "control-flow diffs",
        ),
        (
            DivergenceKind::InsertedOrDeleted,
            "insertion/deletion",
            "insertions/deletions",
        ),
    ];
    let parts: Vec<String> = kinds
        .iter()
        .filter_map(|&(kind, one, many)| {
            let n = hunks.iter().filter(|h| h.kind == kind).count();
            (n > 0).then(|| plural(n, one, many))
        })
        .collect();
    let mut summary = format!("{} across {shared}", parts.join(", "));
    if hunks.len() > MAX_HUNKS {
        summary.push_str(&format!(" (showing {MAX_HUNKS} of {} hunks)", hunks.len()));
    }
    summary
}

fn plural(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

// ---------------------------------------------------------------------------
// Tokens
// ---------------------------------------------------------------------------

/// One flat token; groups are flattened into open/close delimiter tokens.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Lit(String),
    Punct(char),
}

impl Tok {
    fn render(&self) -> String {
        match self {
            Tok::Ident(s) | Tok::Lit(s) => s.clone(),
            Tok::Punct(c) => c.to_string(),
        }
    }

    fn is_literal(&self) -> bool {
        match self {
            Tok::Lit(_) => true,
            Tok::Ident(s) => s == "true" || s == "false",
            Tok::Punct(_) => false,
        }
    }
}

fn tokenize_for_language(line: &str, lang: Option<SourceLanguage>) -> Vec<Tok> {
    if lang == Some(SourceLanguage::Lean) {
        return crate::lang::lean::lex_lean_diff_tokens(line)
            .into_iter()
            .flat_map(|(is_lit, is_ident, text)| {
                if is_lit {
                    vec![Tok::Lit(text)]
                } else if is_ident {
                    vec![Tok::Ident(text)]
                } else {
                    text.chars().map(Tok::Punct).collect()
                }
            })
            .collect();
    }
    tokenize(line)
}

/// Tokenize one source line with `proc_macro2`, dropping comments and doc
/// attributes. A fragment that does not lex on its own (unbalanced delimiters,
/// an unterminated string or block comment) falls back to a flat lexer.
fn tokenize(line: &str) -> Vec<Tok> {
    match TokenStream::from_str(line) {
        Ok(stream) => {
            let mut out = Vec::new();
            flatten(stream, &mut out);
            out
        }
        Err(_) => lex_fragment(line),
    }
}

fn flatten(stream: TokenStream, out: &mut Vec<Tok>) {
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    let mut i = 0;
    while i < tokens.len() {
        // `///` and `//!` comments lex as `#[doc = ...]` / `#![doc = ...]`.
        if let TokenTree::Punct(p) = &tokens[i]
            && p.as_char() == '#'
        {
            let bang = usize::from(
                matches!(tokens.get(i + 1), Some(TokenTree::Punct(b)) if b.as_char() == '!'),
            );
            if let Some(TokenTree::Group(g)) = tokens.get(i + 1 + bang)
                && g.delimiter() == Delimiter::Bracket
                && matches!(g.stream().into_iter().next(), Some(TokenTree::Ident(id)) if id == "doc")
            {
                i += 2 + bang;
                continue;
            }
        }
        match &tokens[i] {
            TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    Delimiter::Parenthesis => (Some('('), Some(')')),
                    Delimiter::Brace => (Some('{'), Some('}')),
                    Delimiter::Bracket => (Some('['), Some(']')),
                    Delimiter::None => (None, None),
                };
                out.extend(open.map(Tok::Punct));
                flatten(g.stream(), out);
                out.extend(close.map(Tok::Punct));
            }
            TokenTree::Ident(id) => out.push(Tok::Ident(id.to_string())),
            TokenTree::Punct(p) => out.push(Tok::Punct(p.as_char())),
            TokenTree::Literal(lit) => out.push(Tok::Lit(lit.to_string())),
        }
        i += 1;
    }
}

/// Best-effort flat lexer for line fragments `proc_macro2` rejects.
fn lex_fragment(line: &str) -> Vec<Tok> {
    let chars: Vec<char> = line.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(&c) = chars.get(i) {
        let next = chars.get(i + 1).copied();
        if c.is_whitespace() {
            i += 1;
        } else if c == '/' && next == Some('/') {
            break;
        } else if c == '/' && next == Some('*') {
            i = find_from(&chars, i + 2, &['*', '/']).map_or(chars.len(), |end| end + 2);
        } else if c == '*' && next == Some('/') {
            // Tail of a block comment opened on an earlier line.
            out.clear();
            i += 2;
        } else if c == '"' {
            let end = closing_quote(&chars, i + 1, '"').unwrap_or(chars.len());
            out.push(Tok::Lit(
                chars[i..end.min(chars.len() - 1) + 1].iter().collect(),
            ));
            i = end + 1;
        } else if c == '\'' {
            // `'x'` or an escape like `'\n'` / `'\u{1F600}'` is a char literal;
            // anything else is a lifetime or label (`'a`).
            let end = match next {
                Some('\\') => closing_quote(&chars, i + 1, '\''),
                Some(_) if chars.get(i + 2) == Some(&'\'') => Some(i + 2),
                _ => None,
            };
            match end {
                Some(end) => {
                    out.push(Tok::Lit(chars[i..=end].iter().collect()));
                    i = end + 1;
                }
                None => {
                    out.push(Tok::Punct('\''));
                    i += 1;
                }
            }
        } else if c.is_ascii_digit() {
            let start = i;
            while let Some(&d) = chars.get(i) {
                let decimal_point = d == '.' && chars.get(i + 1).is_some_and(char::is_ascii_digit);
                if d.is_alphanumeric() || d == '_' || decimal_point {
                    i += 1;
                } else {
                    break;
                }
            }
            out.push(Tok::Lit(chars[start..i].iter().collect()));
        } else if c.is_alphabetic() || c == '_' {
            let start = i;
            while chars
                .get(i)
                .is_some_and(|&d| d.is_alphanumeric() || d == '_')
            {
                i += 1;
            }
            out.push(Tok::Ident(chars[start..i].iter().collect()));
        } else {
            out.push(Tok::Punct(c));
            i += 1;
        }
    }
    out
}

/// Index of the first unescaped `quote` at or after `from`.
fn closing_quote(chars: &[char], from: usize, quote: char) -> Option<usize> {
    let mut i = from;
    while let Some(&c) = chars.get(i) {
        if c == '\\' {
            i += 2;
        } else if c == quote {
            return Some(i);
        } else {
            i += 1;
        }
    }
    None
}

fn find_from(chars: &[char], from: usize, needle: &[char]) -> Option<usize> {
    chars
        .get(from..)?
        .windows(needle.len())
        .position(|w| w == needle)
        .map(|p| p + from)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::normalize::UnitKind;

    fn unit(start_line: usize, end_line: usize) -> CodeUnitRef {
        CodeUnitRef {
            repo: "r".to_owned(),
            path: "p.rs".to_owned(),
            kind: UnitKind::Function,
            symbol: "f".to_owned(),
            start_line,
            end_line,
            line_count: end_line.saturating_sub(start_line) + 1,
            token_count: 0,
            blake3: String::new(),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role: Default::default(),
            visibility: Default::default(),
            package_name: None,
        }
    }

    fn explain(left: &str, right: &str) -> DivergenceReport {
        let l = unit(1, left.lines().count());
        let r = unit(1, right.lines().count());
        explain_divergence(left, &l, right, &r).expect("ranges are in bounds")
    }

    const BASE: &str = "fn mix(xs: &[u64]) -> u64 {
    let mut acc = 17;
    for x in xs {
        acc = acc.wrapping_add(*x);
    }
    acc
}";

    #[test]
    fn identical_units_modulo_whitespace_and_comments_have_no_hunks() {
        let right = "fn mix(xs:&[u64])->u64 {\n\n  // seed\n  let mut acc=17;\n  for x in xs { // walk\n acc = acc.wrapping_add( *x );\n }\n acc\n}";
        let report = explain(BASE, right);
        assert!(report.differing_hunks.is_empty(), "{report:?}");
        assert_eq!(report.shared_lines, 7);
        assert_eq!(report.summary, "no divergence across 7 shared lines");
    }

    #[test]
    fn literal_only_change_is_a_literal_diff() {
        let report = explain(BASE, &BASE.replace("17", "31"));
        assert_eq!(
            report.differing_hunks,
            [DivergenceHunk {
                left_line: 2,
                right_line: 2,
                left_snippet: "let mut acc = 17;".to_owned(),
                right_snippet: "let mut acc = 31;".to_owned(),
                kind: DivergenceKind::LiteralDiff,
            }]
        );
        assert_eq!(report.shared_lines, 6);
        assert_eq!(report.summary, "1 literal diff across 6 shared lines");
    }

    #[test]
    fn method_call_change_is_an_identifier_or_call_diff() {
        let report = explain(BASE, &BASE.replace("wrapping_add", "wrapping_sub"));
        assert_eq!(report.differing_hunks.len(), 1);
        let hunk = &report.differing_hunks[0];
        assert_eq!(hunk.kind, DivergenceKind::IdentifierOrCallDiff);
        assert_eq!((hunk.left_line, hunk.right_line), (4, 4));
        assert_eq!(hunk.right_snippet, "acc = acc.wrapping_sub(*x);");
        assert_eq!(report.summary, "1 call diff across 6 shared lines");
    }

    #[test]
    fn control_flow_change_is_a_control_flow_diff() {
        let report = explain(BASE, &BASE.replace("    acc\n}", "    return acc;\n}"));
        assert_eq!(report.differing_hunks.len(), 1);
        assert_eq!(
            report.differing_hunks[0].kind,
            DivergenceKind::ControlFlowDiff
        );
        // A partial line (`for x in xs {`) lexes via the fallback.
        let report = explain(BASE, &BASE.replace("for x in xs {", "while x < xs {"));
        assert_eq!(
            report.differing_hunks[0].kind,
            DivergenceKind::ControlFlowDiff
        );
    }

    #[test]
    fn inserted_and_deleted_lines_are_reported_with_anchors() {
        let right = BASE.replace("    acc\n}", "    println!(\"{acc}\");\n    acc\n}");
        let report = explain(BASE, &right);
        assert_eq!(
            report.differing_hunks,
            [DivergenceHunk {
                left_line: 6,
                right_line: 6,
                left_snippet: String::new(),
                right_snippet: "println!(\"{acc}\");".to_owned(),
                kind: DivergenceKind::InsertedOrDeleted,
            }]
        );
        let report = explain(&right, BASE);
        assert_eq!(
            report.differing_hunks[0].kind,
            DivergenceKind::InsertedOrDeleted
        );
        assert_eq!(
            report.differing_hunks[0].left_snippet,
            "println!(\"{acc}\");"
        );
        assert_eq!(report.summary, "1 insertion/deletion across 7 shared lines");
    }

    #[test]
    fn mixed_divergence_summary_counts_each_kind() {
        let right = BASE
            .replace("17", "31")
            .replace("wrapping_add", "wrapping_mul")
            .replace("    acc\n}", "    if acc == 0 { return 1; }\n    acc\n}");
        let report = explain(BASE, &right);
        let kinds: Vec<DivergenceKind> = report.differing_hunks.iter().map(|h| h.kind).collect();
        assert_eq!(
            kinds,
            [
                DivergenceKind::LiteralDiff,
                DivergenceKind::IdentifierOrCallDiff,
                DivergenceKind::InsertedOrDeleted,
            ]
        );
        assert_eq!(
            report.summary,
            "1 literal diff, 1 call diff, 1 insertion/deletion across 5 shared lines"
        );
    }

    #[test]
    fn hunks_are_capped_but_counted_in_summary() {
        let left: String = (0..20)
            .map(|i| format!("let a{i} = {i};\nshared();\n"))
            .collect();
        let right: String = (0..20)
            .map(|i| format!("let a{i} = {};\nshared();\n", i + 100))
            .collect();
        let report = explain(&left, &right);
        assert_eq!(report.differing_hunks.len(), MAX_HUNKS);
        assert_eq!(report.shared_lines, 20);
        assert_eq!(
            report.summary,
            "20 literal diffs across 20 shared lines (showing 12 of 20 hunks)"
        );
    }

    #[test]
    fn out_of_bounds_ranges_never_panic() {
        assert!(explain_divergence(BASE, &unit(0, 3), BASE, &unit(1, 3)).is_none());
        assert!(explain_divergence(BASE, &unit(50, 60), BASE, &unit(1, 3)).is_none());
        assert!(explain_divergence(BASE, &unit(1, 3), BASE, &unit(5, 2)).is_none());
        assert!(explain_divergence("", &unit(1, 1), BASE, &unit(1, 3)).is_none());
        // An end past EOF is clamped.
        let report = explain_divergence(BASE, &unit(2, 999), BASE, &unit(2, 7)).expect("clamped");
        assert!(report.differing_hunks.is_empty());
        assert_eq!(report.shared_lines, 6);
    }

    #[test]
    fn fallback_lexer_handles_fragments() {
        assert_eq!(
            lex_fragment("match v { Some(n) => \"a{\", 'c' => 1.5e3, // tail"),
            lex_fragment("match v { Some(n) => \"a{\", 'c' => 1.5e3,")
        );
        let toks = lex_fragment("x: &'a str = \"unterminated");
        assert!(toks.contains(&Tok::Lit("\"unterminated".to_owned())));
        assert!(toks.contains(&Tok::Ident("str".to_owned())));
    }

    #[test]
    fn lean_diff_explain_ignores_lean_comments_and_classifies_tactic_diffs() {
        let left_src = "theorem add_bound (a b : Nat) : a ≤ b → a + 1 ≤ b + 1 := by\n  -- left comment\n  intro h\n  simp [Nat.add_comm]\n  omega\n";
        let right_src = "theorem sum_bound (x y : Nat) : x ≤ y → x + 1 ≤ y + 1 := by\n  -- different right comment\n  intro h\n  rw [Nat.add_comm]\n  omega\n";
        let mut l = unit(1, 5);
        l.path = "lean/A.lean".to_owned();
        let mut r = unit(1, 5);
        r.path = "lean/B.lean".to_owned();
        let report = explain_divergence(left_src, &l, right_src, &r).expect("lean diff report");
        assert!(
            report.differing_hunks.iter().any(|h| {
                h.kind == DivergenceKind::ControlFlowDiff
                    && h.left_snippet.contains("simp")
                    && h.right_snippet.contains("rw")
            }),
            "expected tactic diff classified as ControlFlowDiff: {report:?}"
        );
        assert!(
            !report
                .differing_hunks
                .iter()
                .any(|h| h.left_snippet.contains("-- left comment")),
            "Lean line comments should not appear as divergence hunks: {report:?}"
        );
    }
}
