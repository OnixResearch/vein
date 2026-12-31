//! Pure, zero-I/O Nickel-vs-Nickel contract semantic drift detector.
//!
//! Extracts named Nickel contract predicates with anchored ASCII regex patterns
//! (`std.string.is_match "^...$"`) from `.ncl` files (skipping `@generated` sources),
//! groups domain-aligned contracts across files/repositories, compiles each anchored
//! regex into a bounded deterministic finite automaton (DFA) over partitioned ASCII
//! byte classes, and decides exact language inclusion (`L(A) == L(B)`, `L(A) ⊂ L(B)`,
//! `L(B) ⊂ L(A)`, or incomparable) with shortest concrete counterexample witnesses.
//!
//! Strictly pure, zero-I/O, deterministic, and fail-closed on unsupported regex syntax
//! or oversized automata.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::extract::{is_ident_continue, is_ident_start};
use crate::semantic_drift::DriftRelation;

/// Maximum quantifier repetition bound accepted by the DFA compiler (fail-closed).
const MAX_QUANTIFIER_BOUND: usize = 256;

/// Maximum NFA states allowed during regex compilation (fail-closed).
const MAX_NFA_STATES: usize = 1024;

/// Maximum DFA states allowed during subset construction (fail-closed).
const MAX_DFA_STATES: usize = 2048;

/// Maximum product-automaton states visited during language-difference BFS (fail-closed).
const MAX_PRODUCT_STATES: usize = 16_384;

// ---------------------------------------------------------------------------
// Public Types
// ---------------------------------------------------------------------------

/// One named Nickel contract predicate with an anchored ASCII regex pattern.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NickelRegexContract {
    pub repo: String,
    pub path: String,
    pub symbol: String,
    pub line: usize,
    pub regex_pattern: String,
    pub source_snippet: String,
}

/// Exact regular-language comparison outcome between two anchored ASCII regexes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegexLanguageComparison {
    /// `L(lhs) == L(rhs)`.
    Equivalent,
    /// `L(lhs) ⊂ L(rhs)` (`rhs` is strictly weaker; `witness ∈ L(rhs) \ L(lhs)`).
    LhsStrictlyStronger { witness: String },
    /// `L(rhs) ⊂ L(lhs)` (`lhs` is strictly weaker; `witness ∈ L(lhs) \ L(rhs)`).
    RhsStrictlyStronger { witness: String },
    /// Neither language is a subset of the other.
    Incomparable {
        lhs_only_witness: String,
        rhs_only_witness: String,
    },
}

/// One Nickel-vs-Nickel contract drift finding between two domain-aligned `.ncl` sites.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NickelContractDriftFinding {
    pub canonical_repo: String,
    pub canonical_path: String,
    pub canonical_symbol: String,
    pub canonical_line: usize,
    pub canonical_regex: String,
    pub drift_repo: String,
    pub drift_path: String,
    pub drift_symbol: String,
    pub drift_line: usize,
    pub drift_regex: String,
    pub relation: DriftRelation,
    pub shared_stems: Vec<String>,
    /// Concrete ASCII string accepted by `drift_regex` and rejected by `canonical_regex`.
    pub witness: String,
    /// For `incomparable` pairs, concrete ASCII string accepted by `canonical_regex`
    /// and rejected by `drift_regex`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reverse_witness: Option<String>,
    pub high_confidence: bool,
}

/// Deterministic summary report produced by [`find_nickel_contract_drifts`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NickelContractDriftReport {
    pub contracts_extracted: usize,
    pub pairs_compared: usize,
    pub equivalent_count: usize,
    pub strictly_weaker_count: usize,
    pub incomparable_count: usize,
    pub findings: Vec<NickelContractDriftFinding>,
}

// ---------------------------------------------------------------------------
// Compact 128-bit ASCII Character Set
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct AsciiSet {
    lo: u64, // bytes 0..=63
    hi: u64, // bytes 64..=127
}

impl AsciiSet {
    const EMPTY: Self = Self { lo: 0, hi: 0 };

    fn single(b: u8) -> Self {
        let mut s = Self::EMPTY;
        s.insert(b);
        s
    }

    fn insert(&mut self, b: u8) {
        if b < 64 {
            self.lo |= 1u64 << b;
        } else if b < 128 {
            self.hi |= 1u64 << (b - 64);
        }
    }

    fn insert_range(&mut self, lo: u8, hi: u8) {
        for b in lo..=hi.min(127) {
            self.insert(b);
        }
    }

    fn contains(self, b: u8) -> bool {
        if b < 64 {
            (self.lo & (1u64 << b)) != 0
        } else if b < 128 {
            (self.hi & (1u64 << (b - 64))) != 0
        } else {
            false
        }
    }

    fn is_empty(self) -> bool {
        self.lo == 0 && self.hi == 0
    }

    fn intersect(self, other: Self) -> Self {
        Self {
            lo: self.lo & other.lo,
            hi: self.hi & other.hi,
        }
    }

    fn difference(self, other: Self) -> Self {
        Self {
            lo: self.lo & !other.lo,
            hi: self.hi & !other.hi,
        }
    }

    /// Pick a deterministic, human-readable representative byte from this set:
    /// prefers ASCII uppercase/digits/lowercase over punctuation and control bytes.
    fn representative(self) -> Option<u8> {
        if self.is_empty() {
            return None;
        }
        // Prefer readable alphanumeric bytes first: `0-9`, `A-Z`, `a-z`, then printable graphic, then any.
        for &(lo, hi) in &[
            (b'0', b'9'),
            (b'A', b'Z'),
            (b'a', b'z'),
            (0x21, 0x7e),
            (0, 127),
        ] {
            for b in lo..=hi {
                if self.contains(b) {
                    return Some(b);
                }
            }
        }
        None
    }
}

// ---------------------------------------------------------------------------
// Anchored ASCII Regex AST & Parser (General, Pure, Fail-Closed)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum RegexAst {
    Empty,
    Class(AsciiSet),
    Concat(Vec<RegexAst>),
    Alt(Vec<RegexAst>),
    Repeat {
        inner: Box<RegexAst>,
        min: usize,
        max: Option<usize>,
    },
}

fn unescape_regex_literal(b: u8) -> Option<u8> {
    match b {
        b'.' | b'-' | b'/' | b'_' | b':' | b'+' | b'\\' | b'^' | b'$' | b'*' | b'?' | b'('
        | b')' | b'[' | b']' | b'{' | b'}' | b'|' | b',' | b'!' | b'@' | b'#' | b'%' | b'&'
        | b'=' | b';' | b'\'' | b'"' | b'~' | b'`' | b'<' | b'>' => Some(b),
        _ => None,
    }
}

struct RegexParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> RegexParser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_alt(&mut self) -> Option<RegexAst> {
        let mut branches = vec![self.parse_concat()?];
        while self.peek() == Some(b'|') {
            self.pos += 1;
            branches.push(self.parse_concat()?);
        }
        if branches.len() == 1 {
            branches.into_iter().next()
        } else {
            Some(RegexAst::Alt(branches))
        }
    }

    fn parse_concat(&mut self) -> Option<RegexAst> {
        let mut items = Vec::new();
        while let Some(b) = self.peek() {
            if b == b'|' || b == b')' {
                break;
            }
            items.push(self.parse_quantified()?);
        }
        match items.len() {
            0 => Some(RegexAst::Empty),
            1 => items.into_iter().next(),
            _ => Some(RegexAst::Concat(items)),
        }
    }

    fn parse_quantified(&mut self) -> Option<RegexAst> {
        let atom = self.parse_atom()?;
        let Some(b) = self.peek() else {
            return Some(atom);
        };
        let (min, max) = match b {
            b'*' => {
                self.pos += 1;
                (0usize, None)
            }
            b'+' => {
                self.pos += 1;
                (1usize, None)
            }
            b'?' => {
                self.pos += 1;
                (0usize, Some(1usize))
            }
            b'{' => self.parse_brace_quantifier()?,
            _ => return Some(atom),
        };
        // Fail closed on lazy/possessive modifiers (`+?`, `*?`, `++`, `{1,2}?`).
        if matches!(self.peek(), Some(b'?' | b'+' | b'*' | b'{')) {
            return None;
        }
        if min > MAX_QUANTIFIER_BOUND || max.is_some_and(|m| m > MAX_QUANTIFIER_BOUND) {
            return None;
        }
        Some(RegexAst::Repeat {
            inner: Box::new(atom),
            min,
            max,
        })
    }

    fn parse_brace_quantifier(&mut self) -> Option<(usize, Option<usize>)> {
        // Expect `self.bytes[self.pos] == b'{'`.
        self.pos += 1;
        let min = self.parse_usize()?;
        match self.peek()? {
            b'}' => {
                self.pos += 1;
                Some((min, Some(min)))
            }
            b',' => {
                self.pos += 1;
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    Some((min, None))
                } else {
                    let max = self.parse_usize()?;
                    if self.peek() != Some(b'}') || min > max {
                        return None;
                    }
                    self.pos += 1;
                    Some((min, Some(max)))
                }
            }
            _ => None,
        }
    }

    fn parse_usize(&mut self) -> Option<usize> {
        let start = self.pos;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos += 1;
        }
        if self.pos == start {
            return None;
        }
        std::str::from_utf8(self.bytes.get(start..self.pos)?)
            .ok()?
            .parse::<usize>()
            .ok()
    }

    fn parse_atom(&mut self) -> Option<RegexAst> {
        let b = self.peek()?;
        if !b.is_ascii() {
            return None;
        }
        match b {
            b'(' => {
                self.pos += 1;
                if self.peek() == Some(b'?') {
                    if self.bytes.get(self.pos + 1) == Some(&b':') {
                        self.pos += 2;
                    } else {
                        // Fail closed on lookarounds / flags `(?=...)`, `(?!...)`, `(?i)`.
                        return None;
                    }
                }
                let inner = self.parse_alt()?;
                if self.peek() != Some(b')') {
                    return None;
                }
                self.pos += 1;
                Some(inner)
            }
            b'[' => self.parse_char_class(),
            b'\\' => {
                self.pos += 1;
                let esc = self.peek()?;
                self.pos += 1;
                let decoded = unescape_regex_literal(esc)?;
                Some(RegexAst::Class(AsciiSet::single(decoded)))
            }
            // Fail closed on unescaped metacharacters (including `.`, `^`, `$`, quantifiers).
            b'.' | b'^' | b'$' | b'*' | b'+' | b'?' | b'{' | b'}' | b']' | b'|' | b')' => None,
            literal => {
                self.pos += 1;
                Some(RegexAst::Class(AsciiSet::single(literal)))
            }
        }
    }

    fn parse_char_class(&mut self) -> Option<RegexAst> {
        // Expect `self.bytes[self.pos] == b'['`.
        self.pos += 1;
        // Fail closed on negated classes (`[^...]`).
        if self.peek() == Some(b'^') {
            return None;
        }
        let mut atoms: Vec<(u8, bool)> = Vec::new();
        while let Some(b) = self.peek() {
            if !b.is_ascii() {
                return None;
            }
            if b == b']' {
                if atoms.is_empty() {
                    return None;
                }
                self.pos += 1;
                let mut set = AsciiSet::EMPTY;
                let mut i = 0usize;
                while i < atoms.len() {
                    let (lo, _) = atoms[i];
                    if i + 2 < atoms.len() && atoms[i + 1] == (b'-', false) {
                        let (hi, _) = atoms[i + 2];
                        if lo > hi {
                            return None;
                        }
                        set.insert_range(lo, hi);
                        i += 3;
                    } else {
                        set.insert(lo);
                        i += 1;
                    }
                }
                return Some(RegexAst::Class(set));
            }
            if b == b'[' {
                // Fail closed on nested brackets / POSIX classes.
                return None;
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self.peek()?;
                self.pos += 1;
                let decoded = unescape_regex_literal(esc)?;
                atoms.push((decoded, true));
            } else {
                self.pos += 1;
                atoms.push((b, false));
            }
        }
        None
    }
}

fn parse_anchored_regex_ast(pattern: &str) -> Option<RegexAst> {
    if !pattern.is_ascii() {
        return None;
    }
    let inner = pattern.strip_prefix('^')?.strip_suffix('$')?;
    let mut parser = RegexParser {
        bytes: inner.as_bytes(),
        pos: 0,
    };
    let ast = parser.parse_alt()?;
    if parser.pos != parser.bytes.len() {
        return None;
    }
    Some(ast)
}

fn collect_ast_char_sets(ast: &RegexAst, out: &mut Vec<AsciiSet>) {
    match ast {
        RegexAst::Empty => {}
        RegexAst::Class(s) => out.push(*s),
        RegexAst::Concat(items) | RegexAst::Alt(items) => {
            for item in items {
                collect_ast_char_sets(item, out);
            }
        }
        RegexAst::Repeat { inner, .. } => collect_ast_char_sets(inner, out),
    }
}

/// Partition the union of all ASCII byte sets occurring in two regexes into disjoint
/// equivalence classes so DFA transition tables are tiny (typically 2–10 classes).
fn partition_alphabet(sets: &[AsciiSet]) -> Vec<AsciiSet> {
    let mut union = AsciiSet::EMPTY;
    for s in sets {
        union.lo |= s.lo;
        union.hi |= s.hi;
    }
    if union.is_empty() {
        return Vec::new();
    }
    let mut partition = vec![union];
    for &s in sets {
        let mut next = Vec::with_capacity(partition.len() * 2);
        for part in partition {
            let inside = part.intersect(s);
            let outside = part.difference(s);
            if !inside.is_empty() {
                next.push(inside);
            }
            if !outside.is_empty() {
                next.push(outside);
            }
        }
        partition = next;
    }
    partition.sort_by_key(|c| c.representative().unwrap_or(0));
    partition
}

// ---------------------------------------------------------------------------
// Bounded NFA -> DFA Compiler & Product-Automaton Inclusion Checker
// ---------------------------------------------------------------------------

#[derive(Default)]
struct NfaState {
    eps: Vec<usize>,
    /// `(class_idx, target_state)` transitions.
    trans: Vec<(usize, usize)>,
}

struct Nfa {
    states: Vec<NfaState>,
    start: usize,
    accept: usize,
}

impl Nfa {
    fn new_state(&mut self) -> Option<usize> {
        if self.states.len() >= MAX_NFA_STATES {
            return None;
        }
        let id = self.states.len();
        self.states.push(NfaState::default());
        Some(id)
    }

    fn compile_ast(ast: &RegexAst, alphabet: &[AsciiSet]) -> Option<Self> {
        let mut nfa = Self {
            states: Vec::new(),
            start: 0,
            accept: 0,
        };
        let (start, accept) = nfa.build(ast, alphabet)?;
        nfa.start = start;
        nfa.accept = accept;
        Some(nfa)
    }

    fn build(&mut self, ast: &RegexAst, alphabet: &[AsciiSet]) -> Option<(usize, usize)> {
        match ast {
            RegexAst::Empty => {
                let s = self.new_state()?;
                let e = self.new_state()?;
                self.states[s].eps.push(e);
                Some((s, e))
            }
            RegexAst::Class(set) => {
                let s = self.new_state()?;
                let e = self.new_state()?;
                for (cid, &class_set) in alphabet.iter().enumerate() {
                    if !class_set.intersect(*set).is_empty() {
                        self.states[s].trans.push((cid, e));
                    }
                }
                Some((s, e))
            }
            RegexAst::Concat(items) => {
                if items.is_empty() {
                    return self.build(&RegexAst::Empty, alphabet);
                }
                let mut iter = items.iter();
                let (first_s, mut cur_e) = self.build(iter.next()?, alphabet)?;
                for item in iter {
                    let (next_s, next_e) = self.build(item, alphabet)?;
                    self.states[cur_e].eps.push(next_s);
                    cur_e = next_e;
                }
                Some((first_s, cur_e))
            }
            RegexAst::Alt(branches) => {
                let s = self.new_state()?;
                let e = self.new_state()?;
                for br in branches {
                    let (bs, be) = self.build(br, alphabet)?;
                    self.states[s].eps.push(bs);
                    self.states[be].eps.push(e);
                }
                Some((s, e))
            }
            RegexAst::Repeat { inner, min, max } => {
                let start = self.new_state()?;
                let mut cur = start;
                // Required `min` repetitions.
                for _ in 0..*min {
                    let (is, ie) = self.build(inner, alphabet)?;
                    self.states[cur].eps.push(is);
                    cur = ie;
                }
                match max {
                    None => {
                        // Zero-or-more tail (`*`).
                        let (is, ie) = self.build(inner, alphabet)?;
                        let end = self.new_state()?;
                        self.states[cur].eps.push(is);
                        self.states[cur].eps.push(end);
                        self.states[ie].eps.push(is);
                        self.states[ie].eps.push(end);
                        Some((start, end))
                    }
                    Some(max_val) => {
                        let extra = max_val.saturating_sub(*min);
                        if extra == 0 {
                            return Some((start, cur));
                        }
                        let end = self.new_state()?;
                        self.states[cur].eps.push(end);
                        for _ in 0..extra {
                            let (is, ie) = self.build(inner, alphabet)?;
                            self.states[cur].eps.push(is);
                            self.states[ie].eps.push(end);
                            cur = ie;
                        }
                        Some((start, end))
                    }
                }
            }
        }
    }

    fn epsilon_closure(&self, seeds: &[usize]) -> Vec<usize> {
        let mut visited = vec![false; self.states.len()];
        let mut stack: Vec<usize> = Vec::new();
        for &s in seeds {
            if !visited[s] {
                visited[s] = true;
                stack.push(s);
            }
        }
        while let Some(u) = stack.pop() {
            for &v in &self.states[u].eps {
                if !visited[v] {
                    visited[v] = true;
                    stack.push(v);
                }
            }
        }
        let mut out = Vec::new();
        for (idx, &v) in visited.iter().enumerate() {
            if v {
                out.push(idx);
            }
        }
        out
    }
}

struct Dfa {
    /// `trans[state][class_idx] = next_state`.
    trans: Vec<Vec<usize>>,
    accept: Vec<bool>,
    /// Index of the canonical dead (trap) state, if present (`!accept[s]` and all self-loops).
    dead_state: Option<usize>,
}

impl Dfa {
    fn from_nfa(nfa: &Nfa, alphabet_len: usize) -> Option<Self> {
        let mut state_map: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
        let mut queue: VecDeque<Vec<usize>> = VecDeque::new();
        let mut trans: Vec<Vec<usize>> = Vec::new();
        let mut accept: Vec<bool> = Vec::new();

        let start_set = nfa.epsilon_closure(&[nfa.start]);
        let start_accept = start_set.binary_search(&nfa.accept).is_ok();
        state_map.insert(start_set.clone(), 0);
        accept.push(start_accept);
        trans.push(vec![0; alphabet_len]);
        queue.push_back(start_set);

        let mut dfa_idx = 0usize;
        while let Some(subset) = queue.pop_front() {
            for cid in 0..alphabet_len {
                let mut moved = Vec::new();
                for &u in &subset {
                    for &(t_cid, target) in &nfa.states[u].trans {
                        if t_cid == cid {
                            moved.push(target);
                        }
                    }
                }
                let next_set = nfa.epsilon_closure(&moved);
                let next_id = if let Some(&existing) = state_map.get(&next_set) {
                    existing
                } else {
                    if state_map.len() >= MAX_DFA_STATES {
                        return None;
                    }
                    let id = state_map.len();
                    let is_acc = next_set.binary_search(&nfa.accept).is_ok();
                    state_map.insert(next_set.clone(), id);
                    accept.push(is_acc);
                    trans.push(vec![0; alphabet_len]);
                    queue.push_back(next_set);
                    id
                };
                trans[dfa_idx][cid] = next_id;
            }
            dfa_idx += 1;
        }

        let dead_state = state_map.get(&Vec::new()).copied();
        Some(Self {
            trans,
            accept,
            dead_state,
        })
    }
}

/// Find a shortest concrete ASCII string in `L(a) \ L(b)` via BFS on the product automaton.
///
/// Prefers transitions that send `b` into its dead state (and keeps the same character class
/// when already in `b`'s dead state) so witnesses for uppercase-vs-lowercase hex or
/// prefix-restricted identifiers are clean and human-readable (e.g. `"AAA...AAA"`, `"0"`).
fn find_difference_witness(a: &Dfa, b: &Dfa, alphabet: &[AsciiSet]) -> Option<Option<String>> {
    if a.accept[0] && !b.accept[0] {
        return Some(Some(String::new()));
    }
    let alphabet_len = alphabet.len();
    if alphabet_len == 0 {
        return Some(None);
    }

    let mut visited: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut parent: BTreeMap<(usize, usize), ((usize, usize), usize)> = BTreeMap::new();
    let mut queue: VecDeque<((usize, usize), Option<usize>)> = VecDeque::new();

    visited.insert((0, 0));
    queue.push_back(((0, 0), None));

    while let Some(((sa, sb), prev_cid)) = queue.pop_front() {
        // Order candidate classes: prefer transitions that enter `b`'s dead state (and
        // preserve `prev_cid` when already in `b`'s dead state) while preserving BFS
        // shortest-length optimality.
        let mut cids: Vec<usize> = (0..alphabet_len).collect();
        cids.sort_by_key(|&cid| {
            let next_b = b.trans[sb][cid];
            let hits_dead_b = b.dead_state == Some(next_b);
            let same_as_prev = prev_cid == Some(cid);
            (!hits_dead_b, !(hits_dead_b && same_as_prev), cid)
        });

        for cid in cids {
            let next_a = a.trans[sa][cid];
            if a.dead_state == Some(next_a) {
                continue;
            }
            let next_b = b.trans[sb][cid];
            let next = (next_a, next_b);
            if !visited.insert(next) {
                continue;
            }
            if visited.len() > MAX_PRODUCT_STATES {
                return None;
            }
            parent.insert(next, ((sa, sb), cid));
            if a.accept[next_a] && !b.accept[next_b] {
                let mut rev_bytes = Vec::new();
                let mut cur = next;
                while let Some(&(prev, edge_cid)) = parent.get(&cur) {
                    let rep = alphabet[edge_cid].representative()?;
                    rev_bytes.push(rep);
                    cur = prev;
                }
                rev_bytes.reverse();
                let witness = String::from_utf8(rev_bytes).ok()?;
                return Some(Some(witness));
            }
            queue.push_back((next, Some(cid)));
        }
    }

    Some(None)
}

/// Compare the exact ASCII string languages of two anchored regex patterns (`^...$`).
///
/// Returns `None` fail-closed when either pattern is outside the supported anchored
/// ASCII regular-language fragment or exceeds the bounded DFA state limit.
pub fn compare_anchored_regex_languages(lhs: &str, rhs: &str) -> Option<RegexLanguageComparison> {
    let lhs_ast = parse_anchored_regex_ast(lhs)?;
    let rhs_ast = parse_anchored_regex_ast(rhs)?;

    let mut sets = Vec::new();
    collect_ast_char_sets(&lhs_ast, &mut sets);
    collect_ast_char_sets(&rhs_ast, &mut sets);
    let alphabet = partition_alphabet(&sets);

    let lhs_nfa = Nfa::compile_ast(&lhs_ast, &alphabet)?;
    let rhs_nfa = Nfa::compile_ast(&rhs_ast, &alphabet)?;
    let lhs_dfa = Dfa::from_nfa(&lhs_nfa, alphabet.len())?;
    let rhs_dfa = Dfa::from_nfa(&rhs_nfa, alphabet.len())?;

    let lhs_only = find_difference_witness(&lhs_dfa, &rhs_dfa, &alphabet)?;
    let rhs_only = find_difference_witness(&rhs_dfa, &lhs_dfa, &alphabet)?;

    match (lhs_only, rhs_only) {
        (None, None) => Some(RegexLanguageComparison::Equivalent),
        (None, Some(witness)) => Some(RegexLanguageComparison::LhsStrictlyStronger { witness }),
        (Some(witness), None) => Some(RegexLanguageComparison::RhsStrictlyStronger { witness }),
        (Some(lhs_only_witness), Some(rhs_only_witness)) => {
            Some(RegexLanguageComparison::Incomparable {
                lhs_only_witness,
                rhs_only_witness,
            })
        }
    }
}

// ---------------------------------------------------------------------------
// Nickel `.ncl` Regex Contract Extractor (Pure, Total, Zero-I/O)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum NclTokKind {
    Ident(String),
    Keyword(String),
    Str(String),
    Punct(String),
    Other,
}

#[derive(Debug, Clone)]
struct NclTok {
    kind: NclTokKind,
    start: usize,
    end: usize,
    line: usize,
}

impl NclTok {
    fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.kind, NclTokKind::Keyword(k) if k == kw)
    }

    fn is_punct(&self, p: &str) -> bool {
        matches!(&self.kind, NclTokKind::Punct(s) if s == p)
    }

    fn as_ident(&self) -> Option<&str> {
        match &self.kind {
            NclTokKind::Ident(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match &self.kind {
            NclTokKind::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
}

const NCL_KEYWORDS: &[&str] = &[
    "else", "false", "forall", "fun", "if", "import", "in", "let", "match", "null", "rec", "then",
    "true",
];

fn unescape_plain_ncl_string(raw: &str) -> Option<String> {
    if raw.contains("%{") {
        return None;
    }
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            let esc = chars.next()?;
            match esc {
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                '%' => out.push('%'),
                _ => return None,
            }
        } else {
            out.push(c);
        }
    }
    Some(out)
}

fn lex_ncl_plain_string(src: &str, start: usize) -> Option<(usize, NclTokKind)> {
    let tail = src.get(start..)?;
    let mut chars = tail.char_indices().skip(1);
    while let Some((rel, ch)) = chars.next() {
        match ch {
            '\\' => {
                chars.next()?;
            }
            '"' => {
                let raw = tail.get(1..rel)?;
                let end = start + rel + 1;
                let kind = match unescape_plain_ncl_string(raw) {
                    Some(decoded) => NclTokKind::Str(decoded),
                    None => NclTokKind::Other,
                };
                return Some((end, kind));
            }
            _ => {}
        }
    }
    None
}

fn lex_ncl_multiline_string(src: &str, start: usize) -> Option<(usize, NclTokKind)> {
    let tail = src.get(start..)?;
    if !tail.starts_with('m') {
        return None;
    }
    let after_m = tail.get(1..)?;
    let percents = after_m.bytes().take_while(|&b| b == b'%').count();
    if percents == 0 || !after_m.get(percents..)?.starts_with('"') {
        return None;
    }
    let body_rel = 1 + percents + 1;
    let close = format!("\"{}", "%".repeat(percents));
    let interp = format!("{}{{", "%".repeat(percents));
    let body_tail = tail.get(body_rel..)?;
    let close_rel = body_tail.find(&close)?;
    let body = body_tail.get(..close_rel)?;
    let end = start + body_rel + close_rel + close.len();
    let kind = if body.contains(&interp) {
        NclTokKind::Other
    } else {
        NclTokKind::Str(body.to_owned())
    };
    Some((end, kind))
}

fn lex_ncl(src: &str) -> Vec<NclTok> {
    let mut toks = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'm' && bytes.get(i + 1) == Some(&b'%') {
            if let Some((end, kind)) = lex_ncl_multiline_string(src, i) {
                let start_line = line;
                if let Some(span) = src.get(i..end) {
                    line += span.bytes().filter(|&x| x == b'\n').count();
                }
                toks.push(NclTok {
                    kind,
                    start: i,
                    end,
                    line: start_line,
                });
                i = end;
                continue;
            }
            break;
        }
        if b == b'"' {
            if let Some((end, kind)) = lex_ncl_plain_string(src, i) {
                let start_line = line;
                if let Some(span) = src.get(i..end) {
                    line += span.bytes().filter(|&x| x == b'\n').count();
                }
                toks.push(NclTok {
                    kind,
                    start: i,
                    end,
                    line: start_line,
                });
                i = end;
                continue;
            }
            break;
        }
        if let Some(ch) = src.get(i..).and_then(|s| s.chars().next())
            && is_ident_start(ch)
        {
            let start = i;
            let tail = src.get(i..).unwrap_or_default();
            let len = tail
                .find(|c: char| !is_ident_continue(c))
                .unwrap_or(tail.len());
            i += len;
            let text = src.get(start..i).unwrap_or_default();
            let kind = if NCL_KEYWORDS.contains(&text) {
                NclTokKind::Keyword(text.to_owned())
            } else {
                NclTokKind::Ident(text.to_owned())
            };
            toks.push(NclTok {
                kind,
                start,
                end: i,
                line,
            });
            continue;
        }
        if let Some(two) = src.get(i..i + 2)
            && matches!(two, "=>" | "==" | "!=" | "<=" | ">=" | "&&" | "||" | "|>")
        {
            toks.push(NclTok {
                kind: NclTokKind::Punct(two.to_owned()),
                start: i,
                end: i + 2,
                line,
            });
            i += 2;
            continue;
        }
        let ch_len = src
            .get(i..)
            .and_then(|s| s.chars().next())
            .map_or(1, char::len_utf8);
        let text = src.get(i..i + ch_len).unwrap_or_default();
        toks.push(NclTok {
            kind: NclTokKind::Punct(text.to_owned()),
            start: i,
            end: i + ch_len,
            line,
        });
        i += ch_len;
    }

    toks
}

/// Find the `=` token for a `let` binding or record field, skipping optional `| doc "..."`
/// or contract metadata annotations.
fn find_ncl_binding_eq(toks: &[NclTok], start: usize) -> Option<usize> {
    let mut i = start;
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;
    while i < toks.len() {
        let t = &toks[i];
        if paren == 0 && brace == 0 && bracket == 0 {
            if t.is_punct("=") {
                return Some(i);
            }
            if t.is_punct(",") || t.is_punct("}") || t.is_kw("in") || t.is_kw("let") {
                return None;
            }
        }
        if t.is_punct("(") {
            paren += 1;
        } else if t.is_punct(")") {
            paren = paren.saturating_sub(1);
        } else if t.is_punct("{") {
            brace += 1;
        } else if t.is_punct("}") {
            brace = brace.saturating_sub(1);
        } else if t.is_punct("[") {
            bracket += 1;
        } else if t.is_punct("]") {
            bracket = bracket.saturating_sub(1);
        }
        i += 1;
    }
    None
}

/// Find the exclusive end token index of a binding's RHS (stops at top-level `,`, `}`, or `in`).
fn find_ncl_rhs_end(toks: &[NclTok], rhs_start: usize, is_let: bool) -> usize {
    let mut i = rhs_start;
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;
    while i < toks.len() {
        let t = &toks[i];
        if paren == 0 && brace == 0 && bracket == 0 {
            if is_let && t.is_kw("in") {
                return i;
            }
            if !is_let && (t.is_punct(",") || t.is_punct("}")) {
                return i;
            }
        }
        if t.is_punct("(") {
            paren += 1;
        } else if t.is_punct(")") {
            if paren == 0 {
                return i;
            }
            paren -= 1;
        } else if t.is_punct("{") {
            brace += 1;
        } else if t.is_punct("}") {
            if brace == 0 {
                return i;
            }
            brace -= 1;
        } else if t.is_punct("[") {
            bracket += 1;
        } else if t.is_punct("]") {
            bracket = bracket.saturating_sub(1);
        }
        i += 1;
    }
    i
}

fn can_start_ncl_record_field(prev: Option<&NclTok>) -> bool {
    match prev {
        None => true,
        Some(t) => t.is_punct("{") || t.is_punct(",") || t.is_kw("in"),
    }
}

/// Extract a single anchored `std.string.is_match <pattern>` regex from a binding's RHS tokens.
///
/// Fails closed if the RHS contains multiple `is_match` calls, negation (`!`), disjunction (`||`),
/// or additional non-`is_string` boolean constraints that could alter the accepted language.
fn extract_single_is_match_regex(
    rhs: &[NclTok],
    let_strings: &BTreeMap<String, String>,
) -> Option<String> {
    if rhs.iter().any(|t| t.is_punct("!") || t.is_punct("||")) {
        return None;
    }
    let mut found: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i + 5 < rhs.len() {
        if rhs[i].as_ident() == Some("std")
            && rhs[i + 1].is_punct(".")
            && rhs[i + 2].as_ident() == Some("string")
            && rhs[i + 3].is_punct(".")
            && rhs[i + 4].as_ident() == Some("is_match")
        {
            let arg = &rhs[i + 5];
            let pat = if let Some(s) = arg.as_str() {
                Some(s.to_owned())
            } else if let Some(ident) = arg.as_ident() {
                let_strings.get(ident).cloned()
            } else {
                None
            };
            found.push(pat?);
            i += 6;
            continue;
        }
        i += 1;
    }
    if found.len() != 1 {
        return None;
    }
    // Fail closed if combined with `std.string.length` or other string constraints via `&&`.
    if rhs.iter().any(|t| t.as_ident() == Some("length")) {
        return None;
    }
    let pattern = found.into_iter().next()?;
    // Verify the pattern parses cleanly in our anchored ASCII regex fragment.
    parse_anchored_regex_ast(&pattern)?;
    Some(pattern)
}

/// Extract all named Nickel contract predicates with supported anchored ASCII regexes
/// (`std.string.is_match "^...$"`) from a single `.ncl` source file.
///
/// Skips `@generated` files cleanly.
pub fn extract_nickel_regex_contracts(
    repo: &str,
    path: &str,
    source: &str,
) -> Vec<NickelRegexContract> {
    if crate::is_generated_source(source) {
        return Vec::new();
    }
    let toks = lex_ncl(source);
    let mut let_strings: BTreeMap<String, String> = BTreeMap::new();
    let mut out = Vec::new();

    let mut i = 0usize;
    while i < toks.len() {
        let binding = if toks[i].is_kw("let") {
            let mut j = i + 1;
            if toks.get(j).is_some_and(|t| t.is_kw("rec")) {
                j += 1;
            }
            if let Some(name_tok) = toks.get(j)
                && let Some(sym) = name_tok.as_ident()
                && let Some(eq_idx) = find_ncl_binding_eq(&toks, j + 1)
            {
                Some((
                    sym.to_owned(),
                    name_tok.line,
                    toks[i].start,
                    eq_idx + 1,
                    true,
                ))
            } else {
                None
            }
        } else if let Some(sym) = toks[i].as_ident()
            && can_start_ncl_record_field(i.checked_sub(1).and_then(|p| toks.get(p)))
            && let Some(eq_idx) = find_ncl_binding_eq(&toks, i + 1)
        {
            Some((
                sym.to_owned(),
                toks[i].line,
                toks[i].start,
                eq_idx + 1,
                false,
            ))
        } else {
            None
        };

        if let Some((symbol, line, span_start, rhs_start, is_let)) = binding {
            let rhs_end = find_ncl_rhs_end(&toks, rhs_start, is_let);
            let rhs = toks.get(rhs_start..rhs_end).unwrap_or_default();
            if rhs.len() == 1
                && let Some(lit) = rhs[0].as_str()
            {
                let_strings.insert(symbol.clone(), lit.to_owned());
            } else if let Some(regex_pattern) = extract_single_is_match_regex(rhs, &let_strings) {
                let span_end = rhs_end
                    .checked_sub(1)
                    .and_then(|idx| toks.get(idx))
                    .map_or(span_start, |t| t.end);
                let source_snippet = source
                    .get(span_start..span_end)
                    .unwrap_or_default()
                    .trim()
                    .to_owned();
                out.push(NickelRegexContract {
                    repo: repo.to_owned(),
                    path: path.to_owned(),
                    symbol,
                    line,
                    regex_pattern,
                    source_snippet,
                });
                i = rhs_end;
                continue;
            }
        }
        i += 1;
    }

    out.sort_by(|a, b| {
        (a.repo.as_str(), a.path.as_str(), a.line, a.symbol.as_str()).cmp(&(
            b.repo.as_str(),
            b.path.as_str(),
            b.line,
            b.symbol.as_str(),
        ))
    });
    out
}

// ---------------------------------------------------------------------------
// Domain-Aligned Grouping & Fleet-Wide Nickel Contract Drift Detection
// ---------------------------------------------------------------------------

const GENERIC_CONTRACT_STEMS: &[&str] = &[
    "canonical",
    "check",
    "contract",
    "default",
    "empty",
    "field",
    "is",
    "match",
    "name",
    "non",
    "nonempty",
    "optional",
    "pat",
    "pattern",
    "pred",
    "predicate",
    "raw",
    "re",
    "regex",
    "safe",
    "str",
    "strict",
    "string",
    "text",
    "type",
    "valid",
    "validate",
    "validator",
    "value",
];

/// Split a Nickel identifier (`Blake3Hex`, `sha256_hex`, `stable-id`, `B3Digest`) into
/// normalized lowercase alphanumeric stems, preserving embedded digit boundaries.
fn split_contract_stems(symbol: &str) -> Vec<String> {
    let mut raw_words: Vec<String> = Vec::new();
    let mut cur = String::new();
    let chars: Vec<char> = symbol.chars().collect();
    for (idx, &ch) in chars.iter().enumerate() {
        if !ch.is_ascii_alphanumeric() {
            if !cur.is_empty() {
                raw_words.push(std::mem::take(&mut cur));
            }
            continue;
        }
        let prev = idx.checked_sub(1).and_then(|p| chars.get(p)).copied();
        let next = chars.get(idx + 1).copied();
        let camel_boundary =
            prev.is_some_and(|p| p.is_ascii_lowercase()) && ch.is_ascii_uppercase();
        let acronym_end = prev.is_some_and(|p| p.is_ascii_uppercase())
            && ch.is_ascii_uppercase()
            && next.is_some_and(|n| n.is_ascii_lowercase());
        let digit_to_upper = prev.is_some_and(|p| p.is_ascii_digit()) && ch.is_ascii_uppercase();
        if (camel_boundary || acronym_end || digit_to_upper) && !cur.is_empty() {
            raw_words.push(std::mem::take(&mut cur));
        }
        cur.push(ch.to_ascii_lowercase());
    }
    if !cur.is_empty() {
        raw_words.push(cur);
    }
    raw_words
        .into_iter()
        .filter(|w| !w.is_empty() && !GENERIC_CONTRACT_STEMS.contains(&w.as_str()))
        .collect()
}

fn canonical_symbol_key(symbol: &str) -> String {
    symbol
        .chars()
        .filter(char::is_ascii_alphanumeric)
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

fn is_digest64_contract(stems: &[String], canon: &str) -> bool {
    stems.iter().any(|s| {
        matches!(
            s.as_str(),
            "blake3" | "b3" | "sha256" | "hex64" | "digest" | "digest64" | "cid"
        )
    }) || canon.contains("blake3")
        || canon.contains("sha256")
        || canon.contains("hex64")
        || (stems.iter().any(|s| s == "hex")
            && stems
                .iter()
                .any(|s| s == "64" || s == "hash" || s == "identity"))
}

/// Determine whether two Nickel contract bindings are domain-aligned, returning their
/// shared domain stems when aligned.
fn nickel_domain_affinity(sym_a: &str, sym_b: &str) -> Option<Vec<String>> {
    let canon_a = canonical_symbol_key(sym_a);
    let canon_b = canonical_symbol_key(sym_b);
    if !canon_a.is_empty() && canon_a == canon_b {
        return Some(vec![canon_a]);
    }

    let stems_a = split_contract_stems(sym_a);
    let stems_b = split_contract_stems(sym_b);

    let set_a: BTreeSet<&str> = stems_a.iter().map(String::as_str).collect();
    let set_b: BTreeSet<&str> = stems_b.iter().map(String::as_str).collect();
    let mut shared: Vec<String> = set_a
        .intersection(&set_b)
        .map(|s| (*s).to_owned())
        .collect();

    if is_digest64_contract(&stems_a, &canon_a) && is_digest64_contract(&stems_b, &canon_b) {
        if !shared.iter().any(|s| s == "digest64") {
            shared.push("digest64".to_owned());
        }
        shared.sort();
        shared.dedup();
        return Some(shared);
    }

    // Require either:
    // - >= 2 shared domain stems (e.g. `stable` + `id`, `node` + `id`), or
    // - 1 specific non-overloaded shared domain stem where one contract's stem set is a
    //   subset of the other's (e.g. `Hostname` vs `TargetHostname`), NOT two sibling
    //   contracts that share only a subsystem prefix/suffix while carrying disjoint
    //   qualifying stems on both sides (e.g. `_is_valid_mount_fs_type` vs
    //   `_is_valid_mount_options`, `PamModuleName` vs `PamOption`, `ChangeSlug` vs `RepoSlug`).
    const BROAD_SINGLE_STEMS: &[&str] = &["id", "name", "key", "tag", "label", "code", "hex"];
    let one_is_subset = shared.len() == set_a.len() || shared.len() == set_b.len();
    let has_specific_shared = shared
        .iter()
        .any(|s| !BROAD_SINGLE_STEMS.contains(&s.as_str()));
    if shared.len() >= 2 || (has_specific_shared && one_is_subset) {
        shared.sort();
        return Some(shared);
    }

    None
}

fn drift_relation_rank(rel: DriftRelation) -> u8 {
    match rel {
        DriftRelation::StrictlyWeaker => 0,
        DriftRelation::StrictlyStronger => 1,
        DriftRelation::Incomparable => 2,
        DriftRelation::ProvenEquivalent => 3,
    }
}

/// Detect Nickel-vs-Nickel contract semantic drift across a corpus of `(repo, path, source)`
/// `.ncl` files.
///
/// Extracts named anchored-regex contracts, pairs domain-aligned bindings across files/repos,
/// and compares their exact regular languages via bounded DFA product construction.
/// For every `strictly-weaker` pair, `canonical_*` is oriented to the stricter contract and
/// `drift_*` to the weaker contract, with `witness` accepted by `drift_regex` and rejected
/// by `canonical_regex`.
pub fn find_nickel_contract_drifts(
    sources: &[(String, String, String)],
) -> NickelContractDriftReport {
    let mut contracts: Vec<NickelRegexContract> = Vec::new();
    for (repo, path, source) in sources {
        contracts.extend(extract_nickel_regex_contracts(repo, path, source));
    }
    contracts.sort_by(|a, b| {
        (a.repo.as_str(), a.path.as_str(), a.line, a.symbol.as_str()).cmp(&(
            b.repo.as_str(),
            b.path.as_str(),
            b.line,
            b.symbol.as_str(),
        ))
    });

    let mut pairs_compared = 0usize;
    let mut equivalent_count = 0usize;
    let mut strictly_weaker_count = 0usize;
    let mut incomparable_count = 0usize;
    let mut findings = Vec::new();

    for i in 0..contracts.len() {
        for j in (i + 1)..contracts.len() {
            let a = &contracts[i];
            let b = &contracts[j];
            if a.repo == b.repo && a.path == b.path && a.line == b.line && a.symbol == b.symbol {
                continue;
            }
            let Some(shared_stems) = nickel_domain_affinity(&a.symbol, &b.symbol) else {
                continue;
            };
            let Some(cmp) = compare_anchored_regex_languages(&a.regex_pattern, &b.regex_pattern)
            else {
                continue;
            };
            pairs_compared += 1;
            match cmp {
                RegexLanguageComparison::Equivalent => {
                    equivalent_count += 1;
                }
                RegexLanguageComparison::LhsStrictlyStronger { witness } => {
                    strictly_weaker_count += 1;
                    findings.push(NickelContractDriftFinding {
                        canonical_repo: a.repo.clone(),
                        canonical_path: a.path.clone(),
                        canonical_symbol: a.symbol.clone(),
                        canonical_line: a.line,
                        canonical_regex: a.regex_pattern.clone(),
                        drift_repo: b.repo.clone(),
                        drift_path: b.path.clone(),
                        drift_symbol: b.symbol.clone(),
                        drift_line: b.line,
                        drift_regex: b.regex_pattern.clone(),
                        relation: DriftRelation::StrictlyWeaker,
                        shared_stems,
                        witness,
                        reverse_witness: None,
                        high_confidence: true,
                    });
                }
                RegexLanguageComparison::RhsStrictlyStronger { witness } => {
                    strictly_weaker_count += 1;
                    findings.push(NickelContractDriftFinding {
                        canonical_repo: b.repo.clone(),
                        canonical_path: b.path.clone(),
                        canonical_symbol: b.symbol.clone(),
                        canonical_line: b.line,
                        canonical_regex: b.regex_pattern.clone(),
                        drift_repo: a.repo.clone(),
                        drift_path: a.path.clone(),
                        drift_symbol: a.symbol.clone(),
                        drift_line: a.line,
                        drift_regex: a.regex_pattern.clone(),
                        relation: DriftRelation::StrictlyWeaker,
                        shared_stems,
                        witness,
                        reverse_witness: None,
                        high_confidence: true,
                    });
                }
                RegexLanguageComparison::Incomparable {
                    lhs_only_witness,
                    rhs_only_witness,
                } => {
                    incomparable_count += 1;
                    findings.push(NickelContractDriftFinding {
                        canonical_repo: a.repo.clone(),
                        canonical_path: a.path.clone(),
                        canonical_symbol: a.symbol.clone(),
                        canonical_line: a.line,
                        canonical_regex: a.regex_pattern.clone(),
                        drift_repo: b.repo.clone(),
                        drift_path: b.path.clone(),
                        drift_symbol: b.symbol.clone(),
                        drift_line: b.line,
                        drift_regex: b.regex_pattern.clone(),
                        relation: DriftRelation::Incomparable,
                        shared_stems,
                        witness: rhs_only_witness,
                        reverse_witness: Some(lhs_only_witness),
                        high_confidence: false,
                    });
                }
            }
        }
    }

    findings.sort_by(|a, b| {
        (
            drift_relation_rank(a.relation),
            a.drift_repo.as_str(),
            a.drift_path.as_str(),
            a.drift_line,
            a.drift_symbol.as_str(),
            a.canonical_repo.as_str(),
            a.canonical_path.as_str(),
            a.canonical_line,
            a.canonical_symbol.as_str(),
        )
            .cmp(&(
                drift_relation_rank(b.relation),
                b.drift_repo.as_str(),
                b.drift_path.as_str(),
                b.drift_line,
                b.drift_symbol.as_str(),
                b.canonical_repo.as_str(),
                b.canonical_path.as_str(),
                b.canonical_line,
                b.canonical_symbol.as_str(),
            ))
    });

    NickelContractDriftReport {
        contracts_extracted: contracts.len(),
        pairs_compared,
        equivalent_count,
        strictly_weaker_count,
        incomparable_count,
        findings,
    }
}

// ---------------------------------------------------------------------------
// Built-in Canonical Baselines, Regex Repair Planning & Syntax Validation
// ---------------------------------------------------------------------------

/// Virtual repository label for built-in canonical lowercase Nickel domain baselines.
pub const BUILTIN_CANONICAL_NICKEL_REPO: &str = "vein-builtin";

/// Virtual path label for built-in canonical lowercase Nickel domain baselines.
pub const BUILTIN_CANONICAL_NICKEL_PATH: &str = "<builtin:canonical-domains.ncl>";

/// Built-in canonical lowercase domain regex contracts used by `vein guard` so even a
/// single-file repository catches weaker uppercase-hex drift immediately.
pub const BUILTIN_CANONICAL_NICKEL_SOURCE: &str = "{\n  Blake3Hex = std.contract.from_predicate (std.string.is_match \"^[0-9a-f]{64}$\"),\n  B3Digest = std.contract.from_predicate (std.string.is_match \"^b3:[0-9a-f]{64}$\"),\n}\n";

/// Exact byte-span source edit replacing a weaker Nickel regex literal with a stricter
/// canonical anchored regex literal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NickelRegexRepair {
    pub start_byte: usize,
    pub end_byte: usize,
    pub replacement: String,
    pub description: String,
}

fn format_ncl_string_literal(existing_raw: &str, new_pattern: &str) -> String {
    if let Some(after_m) = existing_raw.strip_prefix('m') {
        let mut percents = after_m.bytes().take_while(|&b| b == b'%').count();
        if percents > 0 && after_m.get(percents..).is_some_and(|s| s.starts_with('"')) {
            while new_pattern.contains(&format!("\"{}", "%".repeat(percents)))
                || new_pattern.contains(&format!("{}{{", "%".repeat(percents)))
            {
                percents += 1;
            }
            let pct = "%".repeat(percents);
            return format!("m{pct}\"{new_pattern}\"{pct}");
        }
    }
    let mut escaped = String::with_capacity(new_pattern.len() + 2);
    escaped.push('"');
    let chars: Vec<char> = new_pattern.chars().collect();
    for (idx, &ch) in chars.iter().enumerate() {
        match ch {
            '\\' => escaped.push_str("\\\\"),
            '"' => escaped.push_str("\\\""),
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            '\t' => escaped.push_str("\\t"),
            '%' if chars.get(idx + 1) == Some(&'{') => escaped.push_str("\\%"),
            other => escaped.push(other),
        }
    }
    escaped.push('"');
    escaped
}

fn find_single_is_match_regex_span(
    rhs: &[NclTok],
    let_string_spans: &BTreeMap<String, (usize, usize)>,
) -> Option<(usize, usize)> {
    if rhs.iter().any(|t| t.is_punct("!") || t.is_punct("||")) {
        return None;
    }
    if rhs.iter().any(|t| t.as_ident() == Some("length")) {
        return None;
    }
    let mut found: Vec<(usize, usize)> = Vec::new();
    let mut i = 0usize;
    while i + 5 < rhs.len() {
        if rhs[i].as_ident() == Some("std")
            && rhs[i + 1].is_punct(".")
            && rhs[i + 2].as_ident() == Some("string")
            && rhs[i + 3].is_punct(".")
            && rhs[i + 4].as_ident() == Some("is_match")
        {
            let arg = &rhs[i + 5];
            let span = if arg.as_str().is_some() {
                Some((arg.start, arg.end))
            } else if let Some(ident) = arg.as_ident() {
                let_string_spans.get(ident).copied()
            } else {
                None
            };
            found.push(span?);
            i += 6;
            continue;
        }
        i += 1;
    }
    if found.len() != 1 {
        return None;
    }
    found.into_iter().next()
}

/// Plan a 1-line byte-span replacement tightening the anchored regex literal inside
/// Nickel contract binding `(symbol, line)` to `canonical_regex`.
///
/// Returns `None` fail-closed if `canonical_regex` is outside the supported anchored ASCII
/// regex fragment or the target literal span cannot be resolved unambiguously.
pub fn plan_nickel_regex_repair(
    source: &str,
    symbol: &str,
    line: usize,
    canonical_regex: &str,
) -> Option<NickelRegexRepair> {
    parse_anchored_regex_ast(canonical_regex)?;
    let toks = lex_ncl(source);
    let mut let_string_spans: BTreeMap<String, (usize, usize)> = BTreeMap::new();

    let mut i = 0usize;
    while i < toks.len() {
        let binding = if toks[i].is_kw("let") {
            let mut j = i + 1;
            if toks.get(j).is_some_and(|t| t.is_kw("rec")) {
                j += 1;
            }
            if let Some(name_tok) = toks.get(j)
                && let Some(sym) = name_tok.as_ident()
                && let Some(eq_idx) = find_ncl_binding_eq(&toks, j + 1)
            {
                Some((sym, name_tok.line, eq_idx + 1, true))
            } else {
                None
            }
        } else if let Some(sym) = toks[i].as_ident()
            && can_start_ncl_record_field(i.checked_sub(1).and_then(|p| toks.get(p)))
            && let Some(eq_idx) = find_ncl_binding_eq(&toks, i + 1)
        {
            Some((sym, toks[i].line, eq_idx + 1, false))
        } else {
            None
        };

        if let Some((sym, bind_line, rhs_start, is_let)) = binding {
            let rhs_end = find_ncl_rhs_end(&toks, rhs_start, is_let);
            let rhs = toks.get(rhs_start..rhs_end).unwrap_or_default();
            if rhs.len() == 1 && rhs[0].as_str().is_some() {
                let_string_spans.insert(sym.to_owned(), (rhs[0].start, rhs[0].end));
            } else if sym == symbol && bind_line == line {
                let (start_byte, end_byte) =
                    find_single_is_match_regex_span(rhs, &let_string_spans)?;
                let existing_raw = source.get(start_byte..end_byte)?;
                let replacement = format_ncl_string_literal(existing_raw, canonical_regex);
                return Some(NickelRegexRepair {
                    start_byte,
                    end_byte,
                    replacement,
                    description: format!(
                        "tighten `{symbol}` regex literal to canonical `{canonical_regex}`"
                    ),
                });
            }
        }
        i += 1;
    }

    None
}

/// Pure, zero-I/O structural syntax validator for `.ncl` files (verifies terminated plain
/// and multiline string literals and balanced `()`, `{}`, `[]` delimiters).
pub fn validate_nickel_syntax(source: &str) -> Result<(), String> {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut stack: Vec<(char, usize)> = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'm' && bytes.get(i + 1) == Some(&b'%') {
            if let Some((end, _)) = lex_ncl_multiline_string(source, i) {
                if let Some(span) = source.get(i..end) {
                    line += span.bytes().filter(|&x| x == b'\n').count();
                }
                i = end;
                continue;
            }
            return Err(format!(
                "Nickel syntax error: unterminated multiline string starting at line {line}"
            ));
        }
        if b == b'"' {
            if let Some((end, _)) = lex_ncl_plain_string(source, i) {
                if let Some(span) = source.get(i..end) {
                    line += span.bytes().filter(|&x| x == b'\n').count();
                }
                i = end;
                continue;
            }
            return Err(format!(
                "Nickel syntax error: unterminated string literal starting at line {line}"
            ));
        }
        match b {
            b'(' => stack.push((')', line)),
            b'{' => stack.push(('}', line)),
            b'[' => stack.push((']', line)),
            b')' | b'}' | b']' => {
                let got = char::from(b);
                match stack.pop() {
                    Some((expected, _)) if expected == got => {}
                    Some((expected, open_line)) => {
                        return Err(format!(
                            "Nickel syntax error: mismatched delimiter `{got}` at line {line} (expected `{expected}` for delimiter opened at line {open_line})"
                        ));
                    }
                    None => {
                        return Err(format!(
                            "Nickel syntax error: unexpected closing delimiter `{got}` at line {line}"
                        ));
                    }
                }
            }
            _ => {}
        }
        let ch_len = source
            .get(i..)
            .and_then(|s| s.chars().next())
            .map_or(1, char::len_utf8);
        i += ch_len;
    }

    if let Some((expected, open_line)) = stack.pop() {
        return Err(format!(
            "Nickel syntax error: unclosed delimiter (expected `{expected}` for delimiter opened at line {open_line})"
        ));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_uppercase_vs_lowercase_hex64_weaker_drift_with_64_byte_witness() {
        let sources = vec![
            (
                "repo-a".to_owned(),
                "contracts/digest.ncl".to_owned(),
                "{\n  Blake3Hex = std.contract.from_predicate (std.string.is_match \"^[0-9a-f]{64}$\"),\n}\n"
                    .to_owned(),
            ),
            (
                "repo-b".to_owned(),
                "contracts/hash.ncl".to_owned(),
                "let Sha256Hex = std.contract.from_predicate (std.string.is_match \"^[0-9a-fA-F]{64}$\") in Sha256Hex\n"
                    .to_owned(),
            ),
        ];

        let report = find_nickel_contract_drifts(&sources);
        assert_eq!(report.contracts_extracted, 2);
        assert_eq!(report.pairs_compared, 1);
        assert_eq!(report.strictly_weaker_count, 1);
        assert_eq!(report.findings.len(), 1);

        let f = &report.findings[0];
        assert_eq!(f.relation, DriftRelation::StrictlyWeaker);
        assert_eq!(f.canonical_symbol, "Blake3Hex");
        assert_eq!(f.drift_symbol, "Sha256Hex");
        assert_eq!(f.witness.len(), 64);
        assert_eq!(f.witness, "A".repeat(64));
        assert!(f.high_confidence);
    }

    #[test]
    fn detects_unbounded_vs_bounded_identifier_weaker_drift_with_concrete_witness() {
        let sources = vec![
            (
                "repo-a".to_owned(),
                "contracts/id.ncl".to_owned(),
                "{\n  StableId = std.contract.from_predicate (std.string.is_match \"^[a-z][a-z0-9_-]{1,63}$\"),\n}\n"
                    .to_owned(),
            ),
            (
                "repo-b".to_owned(),
                "contracts/id.ncl".to_owned(),
                "{\n  StableId = std.contract.from_predicate (std.string.is_match \"^[a-z0-9_-]+$\"),\n}\n"
                    .to_owned(),
            ),
        ];

        let report = find_nickel_contract_drifts(&sources);
        assert_eq!(report.contracts_extracted, 2);
        assert_eq!(report.strictly_weaker_count, 1);
        let f = &report.findings[0];
        assert_eq!(f.relation, DriftRelation::StrictlyWeaker);
        assert_eq!(f.canonical_repo, "repo-a");
        assert_eq!(f.drift_repo, "repo-b");
        assert_eq!(f.witness, "0");
    }

    #[test]
    fn detects_unbounded_length_overrun_witness_when_prefix_matches() {
        let cmp = compare_anchored_regex_languages("^[a-z][a-z0-9_-]{1,63}$", "^[a-z][a-z0-9_-]+$")
            .expect("valid anchored regexes");
        match cmp {
            RegexLanguageComparison::LhsStrictlyStronger { witness } => {
                assert_eq!(witness.len(), 65);
                assert!(witness.as_bytes()[0].is_ascii_lowercase());
            }
            other => panic!("expected LhsStrictlyStronger, got {other:?}"),
        }
    }

    #[test]
    fn aligned_contracts_report_zero_drift_and_skip_generated_files() {
        let sources = vec![
            (
                "repo-a".to_owned(),
                "a.ncl".to_owned(),
                "{\n  Blake3Hex = std.contract.from_predicate (std.string.is_match \"^[0-9a-f]{64}$\"),\n}\n"
                    .to_owned(),
            ),
            (
                "repo-b".to_owned(),
                "b.ncl".to_owned(),
                "{\n  B3Digest = std.contract.from_predicate (std.string.is_match m%\"^[0-9a-f]{64}$\"%),\n}\n"
                    .to_owned(),
            ),
            (
                "repo-c".to_owned(),
                "gen.ncl".to_owned(),
                "# @generated — do not edit\n{\n  Blake3Hex = std.contract.from_predicate (std.string.is_match \"^[0-9a-fA-F]{64}$\"),\n}\n"
                    .to_owned(),
            ),
        ];

        let report = find_nickel_contract_drifts(&sources);
        assert_eq!(report.contracts_extracted, 2);
        assert_eq!(report.equivalent_count, 1);
        assert_eq!(report.strictly_weaker_count, 0);
        assert!(report.findings.is_empty());
    }

    #[test]
    fn generic_modifier_stems_do_not_false_pair_safe_argument_and_safe_executable() {
        let sources = vec![
            (
                "kamacite".to_owned(),
                "domain/exec.ncl".to_owned(),
                "{\n  SafeArgument = std.contract.from_predicate (std.string.is_match \"^[-A-Za-z0-9._/+=:@]+$\"),\n  SafeExecutable = std.contract.from_predicate (std.string.is_match \"^[A-Za-z0-9._/-]+$\"),\n  CanonicalName = std.contract.from_predicate (std.string.is_match \"^[a-z0-9_-]+$\"),\n  ValidName = std.contract.from_predicate (std.string.is_match \"^[a-zA-Z0-9_-]+$\"),\n  RawText = std.contract.from_predicate (std.string.is_match \"^[a-z]+$\"),\n  StrictText = std.contract.from_predicate (std.string.is_match \"^[a-z0-9]+$\"),\n}\n"
                    .to_owned(),
            ),
        ];

        let report = find_nickel_contract_drifts(&sources);
        assert_eq!(report.contracts_extracted, 6);
        assert_eq!(
            report.pairs_compared, 0,
            "generic modifier stems must not pair unrelated contracts: {:?}",
            report.findings
        );
        assert!(report.findings.is_empty());
    }

    #[test]
    fn shared_subsystem_prefix_with_disjoint_qualifiers_does_not_false_pair() {
        let sources = vec![(
            "onixos".to_owned(),
            "lib/host.ncl".to_owned(),
            r#"let _is_valid_mount_fs_type = fun fs => std.is_string fs && std.string.is_match "^[a-z0-9_.-]+$" fs in
let _is_valid_mount_options = fun opts => std.is_string opts && std.string.is_match "^[A-Za-z0-9_,=.:/+-]+$" opts in
let PamModuleName = std.contract.from_predicate (fun v => std.is_string v && std.string.is_match "^pam_[a-z0-9_]+\\.so$" v) in
let PamOption = std.contract.from_predicate (fun v => std.is_string v && std.string.is_match "^[A-Za-z0-9_./:=+,-]+$" v) in
let ChangeSlug = std.contract.from_predicate (std.string.is_match "^[a-z0-9][a-z0-9-]{0,62}$") in
let RepoSlug = std.contract.from_predicate (std.string.is_match "^[a-z0-9][a-z0-9._-]{0,62}$") in
{ PamModuleName, PamOption, ChangeSlug, RepoSlug }
"#
            .to_owned(),
        )];

        let report = find_nickel_contract_drifts(&sources);
        assert_eq!(report.contracts_extracted, 6);
        assert_eq!(
            report.pairs_compared, 0,
            "sibling contracts sharing only one prefix/suffix with disjoint qualifiers must not pair: {:?}",
            report.findings
        );
        assert!(report.findings.is_empty());

        // Single specific stem still matches when one side's stems are a subset of the other's.
        assert_eq!(
            nickel_domain_affinity("Hostname", "TargetHostname"),
            Some(vec!["hostname".to_owned()])
        );
        assert_eq!(nickel_domain_affinity("Id", "NodeId"), None);
    }

    #[test]
    fn genuine_domain_pairs_remain_detected_with_concrete_witnesses() {
        let sources = vec![
            (
                "canonical".to_owned(),
                "domains.ncl".to_owned(),
                "{\n  Blake3Hex = std.contract.from_predicate (std.string.is_match \"^[0-9a-f]{64}$\"),\n  B3Digest = std.contract.from_predicate (std.string.is_match \"^b3:[0-9a-f]{64}$\"),\n  StableId = std.contract.from_predicate (std.string.is_match \"^[a-z][a-z0-9_-]{1,63}$\"),\n  ChangeSlug = std.contract.from_predicate (std.string.is_match \"^[a-z0-9][a-z0-9-]{0,62}$\"),\n  RepoSlug = std.contract.from_predicate (std.string.is_match \"^[a-z0-9][a-z0-9._-]{0,62}$\"),\n  GitRevision = std.contract.from_predicate (std.string.is_match \"^[0-9a-f]{7,40}$\"),\n}\n"
                    .to_owned(),
            ),
            (
                "downstream".to_owned(),
                "contracts.ncl".to_owned(),
                "{\n  Blake3HexContract = std.contract.from_predicate (std.string.is_match \"^[0-9a-fA-F]{64}$\"),\n  HexIdentity = std.contract.from_predicate (std.string.is_match \"^[0-9a-fA-F]{64}$\"),\n  Digest = std.contract.from_predicate (std.string.is_match \"^b3:[0-9a-fA-F]{64}$\"),\n  StableIdContract = std.contract.from_predicate (std.string.is_match \"^[a-z0-9_-]+$\"),\n  ChangeSlugContract = std.contract.from_predicate (std.string.is_match \"^[a-z0-9-]+$\"),\n  RepoSlugContract = std.contract.from_predicate (std.string.is_match \"^[a-z0-9._-]+$\"),\n  GitRevisionContract = std.contract.from_predicate (std.string.is_match \"^[0-9a-fA-F]{7,40}$\"),\n}\n"
                    .to_owned(),
            ),
        ];

        let report = find_nickel_contract_drifts(&sources);
        let blake3_finding = report
            .findings
            .iter()
            .find(|f| {
                f.canonical_symbol == "Blake3Hex"
                    && f.drift_symbol == "Blake3HexContract"
                    && f.relation == DriftRelation::StrictlyWeaker
            })
            .expect("Blake3Hex vs Blake3HexContract strictly-weaker finding");
        assert_eq!(blake3_finding.witness, "A".repeat(64));

        assert!(
            report.findings.iter().any(|f| {
                f.canonical_symbol == "Blake3Hex"
                    && f.drift_symbol == "HexIdentity"
                    && f.relation == DriftRelation::StrictlyWeaker
                    && f.witness == "A".repeat(64)
            }),
            "expected Blake3Hex vs HexIdentity strictly-weaker finding"
        );
        assert!(
            report.findings.iter().any(|f| {
                f.canonical_symbol == "B3Digest"
                    && f.drift_symbol == "Digest"
                    && f.relation == DriftRelation::StrictlyWeaker
                    && f.witness == format!("b3:{}", "A".repeat(64))
            }),
            "expected B3Digest vs Digest strictly-weaker finding"
        );
        for (canon, drift) in [
            ("StableId", "StableIdContract"),
            ("ChangeSlug", "ChangeSlugContract"),
            ("RepoSlug", "RepoSlugContract"),
            ("GitRevision", "GitRevisionContract"),
        ] {
            assert!(
                report.findings.iter().any(|f| {
                    f.canonical_symbol == canon
                        && f.drift_symbol == drift
                        && f.relation == DriftRelation::StrictlyWeaker
                        && !f.witness.is_empty()
                }),
                "expected {canon} vs {drift} strictly-weaker finding"
            );
        }
    }

    #[test]
    fn plan_nickel_regex_repair_tightens_plain_and_multiline_literals_and_validates_syntax() {
        let plain_src = "{\n  Blake3Hex = std.contract.from_predicate (std.string.is_match \"^[0-9a-fA-F]{64}$\"),\n}\n";
        let repair = plan_nickel_regex_repair(plain_src, "Blake3Hex", 2, "^[0-9a-f]{64}$")
            .expect("plain regex repair");
        assert_eq!(repair.replacement, "\"^[0-9a-f]{64}$\"");
        let patched = format!(
            "{}{}{}",
            &plain_src[..repair.start_byte],
            repair.replacement,
            &plain_src[repair.end_byte..]
        );
        assert!(patched.contains("\"^[0-9a-f]{64}$\""));
        assert!(validate_nickel_syntax(&patched).is_ok());

        let multi_src = "{\n  B3Digest = std.contract.from_predicate (std.string.is_match m%\"^b3:[0-9a-fA-F]{64}$\"%),\n}\n";
        let m_repair = plan_nickel_regex_repair(multi_src, "B3Digest", 2, "^b3:[0-9a-f]{64}$")
            .expect("multiline regex repair");
        assert_eq!(m_repair.replacement, "m%\"^b3:[0-9a-f]{64}$\"%");
        let m_patched = format!(
            "{}{}{}",
            &multi_src[..m_repair.start_byte],
            m_repair.replacement,
            &multi_src[m_repair.end_byte..]
        );
        assert!(validate_nickel_syntax(&m_patched).is_ok());

        assert!(validate_nickel_syntax("{ a = \"unterminated }").is_err());
        assert!(validate_nickel_syntax("{ a = (1 + 2] }").is_err());
        assert!(validate_nickel_syntax("{ a = 1").is_err());
    }
}
