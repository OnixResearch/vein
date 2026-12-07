//! Minimal single-hunk unified diff previews for extraction actions.

use std::fmt::Write as _;

/// Render a clean unified diff preview between `old` and `new` file contents.
pub fn render_unified_diff(path: &str, old: &str, new: &str) -> String {
    let old_lines: Vec<&str> = old.lines().collect();
    let new_lines: Vec<&str> = new.lines().collect();

    let mut prefix = 0usize;
    while prefix < old_lines.len()
        && prefix < new_lines.len()
        && old_lines[prefix] == new_lines[prefix]
    {
        prefix += 1;
    }

    let mut suffix = 0usize;
    while suffix < old_lines.len().saturating_sub(prefix)
        && suffix < new_lines.len().saturating_sub(prefix)
        && old_lines[old_lines.len() - 1 - suffix] == new_lines[new_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let old_end = old_lines.len().saturating_sub(suffix);
    let new_end = new_lines.len().saturating_sub(suffix);

    let ctx_before = prefix.saturating_sub(2);
    let ctx_after_old = (old_end + 2).min(old_lines.len());
    let ctx_after_new = (new_end + 2).min(new_lines.len());

    let old_count = ctx_after_old.saturating_sub(ctx_before);
    let new_count = ctx_after_new.saturating_sub(ctx_before);

    let mut out = format!(
        "--- a/{path}\n+++ b/{path}\n@@ -{},{old_count} +{},{new_count} @@\n",
        ctx_before + 1,
        ctx_before + 1,
    );
    let hunks: [(&[&str], char); 4] = [
        (&old_lines[ctx_before..prefix], ' '),
        (&old_lines[prefix..old_end], '-'),
        (&new_lines[prefix..new_end], '+'),
        (&old_lines[old_end..ctx_after_old], ' '),
    ];
    for (lines, marker) in hunks {
        for line in lines {
            // Writing into a `String` is infallible.
            let _ = writeln!(out, "{marker}{line}");
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_context_removed_and_added_lines() {
        let old = "a\nb\nc\nd\ne\n";
        let new = "a\nb\nX\nd\ne\n";
        let diff = render_unified_diff("src/lib.rs", old, new);
        assert_eq!(
            diff,
            "--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,5 +1,5 @@\n a\n b\n-c\n+X\n d\n e\n"
        );
    }

    #[test]
    fn renders_new_file_as_pure_addition() {
        let diff = render_unified_diff("src/new.rs", "", "fn f() {}\n");
        assert_eq!(
            diff,
            "--- a/src/new.rs\n+++ b/src/new.rs\n@@ -1,0 +1,1 @@\n+fn f() {}\n"
        );
    }
}
