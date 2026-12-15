//! Thin PR-diff line-range resolver for `--diff-base <REV>` scoping.
//!
//! Parses `git diff --unified=0 --no-color` output into deterministic, sorted, merged
//! 1-based inclusive line ranges per repository-relative path so `vein-cli` can filter
//! findings to functions touched by a branch or working-tree edit.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

/// Parse `git diff --unified=0` output into sorted, coalesced 1-based inclusive line
/// ranges `(start, end)` keyed by normalized repository-relative path.
///
/// Tracks newly added files (`--- /dev/null` / `+++ b/<path>`), skips deleted files
/// (`+++ /dev/null`), and anchors pure-deletion hunks (`+start,0`) at `start.max(1)`
/// so deletions inside a function still match that function's span.
pub(crate) fn parse_unified_zero_diff(diff_text: &str) -> BTreeMap<String, Vec<(usize, usize)>> {
    let mut ranges_by_file: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
    let mut current_file: Option<String> = None;
    let mut old_rem: usize = 0;
    let mut new_rem: usize = 0;

    for raw_line in diff_text.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);

        if line.starts_with("diff --git ") {
            current_file = None;
            old_rem = 0;
            new_rem = 0;
            continue;
        }

        if let Some(hunk) = parse_hunk_header(line) {
            if let Some(path) = &current_file {
                ranges_by_file
                    .entry(path.clone())
                    .or_default()
                    .push(hunk.range);
            }
            old_rem = hunk.old_count;
            new_rem = hunk.new_count;
            continue;
        }

        if old_rem > 0 || new_rem > 0 {
            if line.starts_with('+') && new_rem > 0 {
                new_rem -= 1;
                continue;
            }
            if line.starts_with('-') && old_rem > 0 {
                old_rem -= 1;
                continue;
            }
            if line.starts_with(' ') && old_rem > 0 && new_rem > 0 {
                old_rem -= 1;
                new_rem -= 1;
                continue;
            }
            if line.starts_with('\\') {
                continue;
            }
            // Synthetic/bodyless diff snippet jumped straight to the next header.
            old_rem = 0;
            new_rem = 0;
        }

        if let Some(parsed) = parse_plus_header(line) {
            current_file = parsed;
        }
    }

    for ranges in ranges_by_file.values_mut() {
        coalesce_ranges(ranges);
    }
    ranges_by_file
}

/// Return `true` when `line` (1-based) in `rel_path` falls within `window` lines of any
/// changed hunk in `changed`.
///
/// Using a non-zero `window` lets an edit deep inside a function body match the
/// function's recorded `start_line`.
pub(crate) fn site_in_diff(
    changed: &BTreeMap<String, Vec<(usize, usize)>>,
    rel_path: &str,
    line: usize,
    window: usize,
) -> bool {
    let normalized = normalize_rel_path(rel_path);
    let Some(ranges) = changed.get(normalized.as_ref()) else {
        return false;
    };
    let line = line.max(1);
    ranges.iter().any(|&(start, end)| {
        line >= start.saturating_sub(window) && line <= end.saturating_add(window)
    })
}

/// Return `true` when `[start_line, end_line]` (1-based, inclusive) in `rel_path` overlaps
/// any changed hunk in `changed`.
pub(crate) fn range_in_diff(
    changed: &BTreeMap<String, Vec<(usize, usize)>>,
    rel_path: &str,
    start_line: usize,
    end_line: usize,
) -> bool {
    let normalized = normalize_rel_path(rel_path);
    let Some(ranges) = changed.get(normalized.as_ref()) else {
        return false;
    };
    let start = start_line.max(1);
    let end = end_line.max(start);
    ranges
        .iter()
        .any(|&(h_start, h_end)| start <= h_end && h_start <= end)
}

/// Resolve changed line ranges in `repo_dir` relative to `diff_base` by merging:
/// 1. Committed branch changes: `git -C <repo_dir> diff --unified=0 --no-color <diff_base>...HEAD`
/// 2. Working-tree (staged + unstaged) edits: `git -C <repo_dir> diff --unified=0 --no-color HEAD`
pub(crate) fn resolve_git_diff_ranges(
    repo_dir: &Path,
    diff_base: &str,
) -> Result<BTreeMap<String, Vec<(usize, usize)>>, String> {
    let diff_base = diff_base.trim();
    if diff_base.is_empty() || diff_base.starts_with('-') {
        return Err(format!("invalid --diff-base revision `{diff_base}`"));
    }

    let range_spec = format!("{diff_base}...HEAD");
    let branch_diff = run_git_diff(
        repo_dir,
        &["diff", "--unified=0", "--no-color", &range_spec],
    )?;
    let worktree_diff = run_git_diff(repo_dir, &["diff", "--unified=0", "--no-color", "HEAD"])?;

    let mut merged = parse_unified_zero_diff(&branch_diff);
    merge_diff_ranges(&mut merged, parse_unified_zero_diff(&worktree_diff));
    Ok(merged)
}

fn run_git_diff(repo_dir: &Path, args: &[&str]) -> Result<String, String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(args)
        .output()
        .map_err(|err| format!("failed to run git in {}: {err}", repo_dir.display()))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "git -C {} {} failed ({}): {}",
            repo_dir.display(),
            args.join(" "),
            output.status,
            stderr.trim(),
        ));
    }

    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

fn merge_diff_ranges(
    target: &mut BTreeMap<String, Vec<(usize, usize)>>,
    extra: BTreeMap<String, Vec<(usize, usize)>>,
) {
    for (path, ranges) in extra {
        let entry = target.entry(path).or_default();
        entry.extend(ranges);
        coalesce_ranges(entry);
    }
}

fn coalesce_ranges(ranges: &mut Vec<(usize, usize)>) {
    if ranges.len() <= 1 {
        return;
    }
    ranges.sort_unstable();
    let mut write_idx = 0usize;
    for read_idx in 1..ranges.len() {
        let (next_start, next_end) = ranges[read_idx];
        let (_, cur_end) = ranges[write_idx];
        if next_start <= cur_end.saturating_add(1) {
            if next_end > cur_end {
                ranges[write_idx].1 = next_end;
            }
        } else {
            write_idx += 1;
            ranges[write_idx] = (next_start, next_end);
        }
    }
    ranges.truncate(write_idx + 1);
}

struct ParsedHunk {
    old_count: usize,
    new_count: usize,
    range: (usize, usize),
}

fn parse_hunk_header(line: &str) -> Option<ParsedHunk> {
    let after_open = line.strip_prefix("@@ ")?;
    let header_end = after_open.find(" @@")?;
    let header = &after_open[..header_end];

    let mut old_count = None;
    let mut new_spec = None;
    for token in header.split_whitespace() {
        if let Some(rest) = token.strip_prefix('-') {
            let (_, count) = parse_line_count(rest)?;
            old_count = Some(count);
        } else if let Some(rest) = token.strip_prefix('+') {
            new_spec = Some(parse_line_count(rest)?);
        }
    }

    let (new_start, new_count) = new_spec?;
    let range = if new_count == 0 {
        let anchor = new_start.max(1);
        (anchor, anchor)
    } else {
        let start = new_start.max(1);
        (start, start.saturating_add(new_count - 1))
    };

    Some(ParsedHunk {
        old_count: old_count.unwrap_or(0),
        new_count,
        range,
    })
}

fn parse_line_count(spec: &str) -> Option<(usize, usize)> {
    match spec.split_once(',') {
        Some((start_str, count_str)) => Some((
            start_str.parse::<usize>().ok()?,
            count_str.parse::<usize>().ok()?,
        )),
        None => Some((spec.parse::<usize>().ok()?, 1)),
    }
}

/// Returns `Some(Some(path))` for `+++ b/<path>`, `Some(None)` for `+++ /dev/null`,
/// and `None` if `line` is not a `+++ ` file header.
fn parse_plus_header(line: &str) -> Option<Option<String>> {
    let rest = line.strip_prefix("+++ ")?;
    let raw_path = rest.split('\t').next().unwrap_or(rest);
    if raw_path == "/dev/null" {
        return Some(None);
    }
    let unquoted = unquote_git_path(raw_path);
    let stripped = unquoted.strip_prefix("b/").unwrap_or(&unquoted);
    let normalized = normalize_rel_path(stripped);
    if normalized.is_empty() {
        Some(None)
    } else {
        Some(Some(normalized.into_owned()))
    }
}

fn unquote_git_path(raw: &str) -> Cow<'_, str> {
    if !(raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"')) {
        return Cow::Borrowed(raw);
    }
    let inner = &raw[1..raw.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    Cow::Owned(out)
}

fn normalize_rel_path(path: &str) -> Cow<'_, str> {
    let mut trimmed = path;
    while let Some(rest) = trimmed.strip_prefix("./") {
        trimmed = rest;
    }
    if trimmed.contains('\\') {
        Cow::Owned(trimmed.replace('\\', "/"))
    } else {
        Cow::Borrowed(trimmed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn parses_modified_added_deleted_and_coalesced_hunks() {
        let diff = "\
diff --git a/crates/a/src/lib.rs b/crates/a/src/lib.rs
index 1111111..2222222 100644
--- a/crates/a/src/lib.rs
+++ b/crates/a/src/lib.rs
@@ -20,2 +25,3 @@ fn later()
-old1
-old2
+new1
+new2
+new3
@@ -5 +5 @@ fn single_line()
-a
+b
@@ -22,0 +28,2 @@ fn adjacent()
+adj1
+adj2
@@ -40,3 +42,0 @@ fn deletion_only()
-del1
-del2
-del3
diff --git a/crates/a/src/new_file.rs b/crates/a/src/new_file.rs
new file mode 100644
index 0000000..3333333
--- /dev/null
+++ b/crates/a/src/new_file.rs
@@ -0,0 +1,12 @@
+pub fn brand_new() {}
diff --git a/crates/a/src/removed.rs b/crates/a/src/removed.rs
deleted file mode 100644
index 4444444..0000000
--- a/crates/a/src/removed.rs
+++ /dev/null
@@ -1,8 +0,0 @@
-pub fn gone() {}
diff --git a/src/my file.rs b/src/my file.rs
--- \"a/src/my file.rs\"
+++ \"b/src/my file.rs\"
@@ -1,0 +3,2 @@
+x
+y
";
        let parsed = parse_unified_zero_diff(diff);
        assert_eq!(
            parsed.get("crates/a/src/lib.rs"),
            Some(&vec![(5, 5), (25, 29), (42, 42)])
        );
        assert_eq!(parsed.get("crates/a/src/new_file.rs"), Some(&vec![(1, 12)]));
        assert!(!parsed.contains_key("crates/a/src/removed.rs"));
        assert_eq!(parsed.get("src/my file.rs"), Some(&vec![(3, 4)]));
    }

    #[test]
    fn hunk_body_lines_resembling_headers_do_not_corrupt_file_tracking() {
        let diff = "\
diff --git a/proofs/Check.lean b/proofs/Check.lean
--- a/proofs/Check.lean
+++ b/proofs/Check.lean
@@ -4,1 +4,1 @@
--- old lean comment
+++ b/not/a/real/file.lean
@@ -10,0 +12,2 @@
+def a := 1
+def b := 2
";
        let parsed = parse_unified_zero_diff(diff);
        assert_eq!(parsed.len(), 1);
        assert_eq!(
            parsed.get("proofs/Check.lean"),
            Some(&vec![(4, 4), (12, 13)])
        );
    }

    #[test]
    fn site_in_diff_respects_window_normalization_and_bounds() {
        let mut changed = BTreeMap::new();
        changed.insert("src/lib.rs".to_owned(), vec![(20, 25), (100, 102)]);

        // Exact hit with window = 0.
        assert!(site_in_diff(&changed, "src/lib.rs", 20, 0));
        assert!(site_in_diff(&changed, "./src/lib.rs", 25, 0));
        assert!(!site_in_diff(&changed, "src/lib.rs", 19, 0));

        // Function starting at line 10 matches an edit at line 20..=25 when window >= 10.
        assert!(site_in_diff(&changed, "src/lib.rs", 10, 10));
        assert!(!site_in_diff(&changed, "src/lib.rs", 9, 10));
        assert!(site_in_diff(&changed, "src/lib.rs", 35, 10));
        assert!(!site_in_diff(&changed, "src/lib.rs", 36, 10));

        // Unknown file & overflow-safe window.
        assert!(!site_in_diff(&changed, "src/other.rs", 20, 100));
        assert!(site_in_diff(&changed, "src/lib.rs", 1, usize::MAX));
    }

    #[test]
    fn merge_diff_ranges_coalesces_overlapping_and_adjacent_intervals() {
        let mut base = BTreeMap::new();
        base.insert("src/a.rs".to_owned(), vec![(10, 15), (30, 35)]);
        let mut extra = BTreeMap::new();
        extra.insert("src/a.rs".to_owned(), vec![(16, 20), (29, 31)]);
        extra.insert("src/b.rs".to_owned(), vec![(1, 5)]);

        merge_diff_ranges(&mut base, extra);
        assert_eq!(base.get("src/a.rs"), Some(&vec![(10, 20), (29, 35)]));
        assert_eq!(base.get("src/b.rs"), Some(&vec![(1, 5)]));
    }

    fn git(dir: &Path, args: &[&str]) {
        let output = Command::new("git")
            .arg("-C")
            .arg(dir)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Vein Test")
            .env("GIT_AUTHOR_EMAIL", "vein@example.com")
            .env("GIT_COMMITTER_NAME", "Vein Test")
            .env("GIT_COMMITTER_EMAIL", "vein@example.com")
            .output()
            .expect("spawn git");
        assert!(
            output.status.success(),
            "git {args:?} failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
    }

    #[test]
    fn resolve_git_diff_ranges_merges_branch_staged_and_unstaged_edits() {
        let dir = std::env::temp_dir().join(format!("vein-git-diff-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).expect("mkdir");

        git(&dir, &["init", "-b", "main"]);
        fs::write(
            dir.join("src/lib.rs"),
            "line1\nline2\nline3\nline4\nline5\nline6\nline7\nline8\nline9\nline10\n",
        )
        .expect("write base");
        git(&dir, &["add", "."]);
        git(&dir, &["commit", "-m", "base"]);

        git(&dir, &["checkout", "-b", "feat"]);
        // Committed edit on line 2 + newly added committed file.
        fs::write(
            dir.join("src/lib.rs"),
            "line1\nLINE2_BRANCH\nline3\nline4\nline5\nline6\nline7\nline8\nline9\nline10\n",
        )
        .expect("write branch edit");
        fs::write(dir.join("src/added.rs"), "pub fn a() {}\npub fn b() {}\n").expect("write added");
        git(&dir, &["add", "."]);
        git(&dir, &["commit", "-m", "branch edit"]);

        // Staged edit on line 6.
        fs::write(
            dir.join("src/lib.rs"),
            "line1\nLINE2_BRANCH\nline3\nline4\nline5\nLINE6_STAGED\nline7\nline8\nline9\nline10\n",
        )
        .expect("write staged");
        git(&dir, &["add", "src/lib.rs"]);

        // Unstaged edit on line 9.
        fs::write(
            dir.join("src/lib.rs"),
            "line1\nLINE2_BRANCH\nline3\nline4\nline5\nLINE6_STAGED\nline7\nline8\nLINE9_UNSTAGED\nline10\n",
        )
        .expect("write unstaged");

        let ranges = resolve_git_diff_ranges(&dir, "main").expect("resolve diff");
        assert_eq!(
            ranges.get("src/lib.rs"),
            Some(&vec![(2, 2), (6, 6), (9, 9)])
        );
        assert_eq!(ranges.get("src/added.rs"), Some(&vec![(1, 2)]));

        assert!(resolve_git_diff_ranges(&dir, "-flag").is_err());
        assert!(resolve_git_diff_ranges(&dir, "nonexistent-rev-xyz").is_err());

        let _ = fs::remove_dir_all(&dir);
    }
}
