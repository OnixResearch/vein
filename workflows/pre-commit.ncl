# OnixResearch/vein diff-routed concurrent pre-commit verification DAG (Lattice V3).
#
# Auto-discovered and executed by `lattice pre-commit` with per-subtree content-addressed
# caching (`LATTICE_CACHE_SCOPE`) under `.git/lattice-precommit-store`.
#
# Validate:  lattice import --check workflows/pre-commit.ncl
# Lint:      lattice lint --strict workflows/pre-commit.ncl
# Simulate:  lattice sim --all-branches workflows/pre-commit.ncl
let Port = { id | Number, label | String, type_tag | String } in
let Node = {
  id | Number,
  label | String,
  x | Number,
  y | Number,
  input_ports | Array Port,
  output_ports | Array Port,
} in
let Edge = { source | Number, target | Number } in
let EnvVar = { key | String, value | String } in
let SecretEnvVar = {
  name | String,
  provider | String,
  key | String,
  field | Array String,
} in
let ConditionBranch = { label | String, predicate | String } in
let NodeConfig = {
  node_id | Number,
  kind | String,
  command | String,
  cwd | Array String,
  env | Array EnvVar,
  secret_env | Array SecretEnvVar,
  http_method | String,
  url | String,
  headers | Array EnvVar,
  body | Array String,
  file_operation | String,
  file_path | String,
  file_content | Array String,
  overwrite | Bool,
  allowed_roots | Array String,
  timeout_secs | Number,
  pipe_stdin | Bool,
  condition_branches | Array ConditionBranch | default = [],
  merge_policy | String | default = "",
  merge_required_inputs | Array String | default = [],
} in
let Meta = {
  name | String,
  description | String,
  created | String,
  modified | String,
} in
let Workflow = {
  meta | Meta,
  nodes | Array Node,
  edges | Array Edge,
  configs | Array NodeConfig,
} in

let root_shell_node = fun nid node_label px py => {
  id = nid,
  label = node_label,
  x = px,
  y = py,
  input_ports = [],
  output_ports = [
    { id = nid * 10 + 1, label = "stdout", type_tag = "string" },
    { id = nid * 10 + 2, label = "stderr", type_tag = "string" },
    { id = nid * 10 + 3, label = "exit", type_tag = "exitcode" },
  ],
} in

let shell_node = fun nid node_label px py => {
  id = nid,
  label = node_label,
  x = px,
  y = py,
  input_ports = [
    { id = nid * 10, label = "stdin", type_tag = "string" },
  ],
  output_ports = [
    { id = nid * 10 + 1, label = "stdout", type_tag = "string" },
    { id = nid * 10 + 2, label = "stderr", type_tag = "string" },
    { id = nid * 10 + 3, label = "exit", type_tag = "exitcode" },
  ],
} in

let route_node = fun nid node_label px py branch_label => {
  id = nid,
  label = node_label,
  x = px,
  y = py,
  input_ports = [
    { id = nid * 10, label = "value", type_tag = "string" },
  ],
  output_ports = [
    { id = nid * 10 + 1, label = branch_label, type_tag = "string" },
  ],
} in

let shell_config = fun nid timeout env_vars cmd => {
  node_id = nid,
  kind = "shell",
  command = cmd,
  cwd = [],
  env = env_vars,
  secret_env = [],
  http_method = "",
  url = "",
  headers = [],
  body = [],
  file_operation = "",
  file_path = "",
  file_content = [],
  overwrite = false,
  allowed_roots = [],
  timeout_secs = timeout,
  pipe_stdin = false,
  condition_branches = [],
  merge_policy = "",
  merge_required_inputs = [],
} in

let route_config = fun nid branch_label pred => {
  node_id = nid,
  kind = "condition",
  command = "",
  cwd = [],
  env = [],
  secret_env = [],
  http_method = "",
  url = "",
  headers = [],
  body = [],
  file_operation = "",
  file_path = "",
  file_content = [],
  overwrite = false,
  allowed_roots = [],
  timeout_secs = 0,
  pipe_stdin = false,
  condition_branches = [
    { label = branch_label, predicate = pred },
  ],
  merge_policy = "",
  merge_required_inputs = [],
} in

let classify = 1 in
let hygiene = 2 in
let route_pre_commit = 3 in
let route_guard = 4 in
let route_octet = 5 in
let route_mneme = 6 in
let check_pre_commit = 10 in
let check_guard = 11 in
let check_octet = 12 in
let check_mneme = 13 in
let merge_settled = 20 in

let shared_deps_paths = [
  "crates/vein-core/",
  "crates/vein-cli/Cargo.toml",
  "crates/vein-cli/src/",
  "Cargo.toml",
  "Cargo.lock",
] in
let pre_commit_paths =
  [
    "crates/vein-cli/tests/pre_commit_hook.rs",
  ]
  @ shared_deps_paths
in
let guard_paths =
  [
    "crates/vein-cli/tests/wave42_guard.rs",
  ]
  @ shared_deps_paths
in
let pre_commit_scope = std.string.join "," pre_commit_paths in
let guard_scope = std.string.join "," guard_paths in
let pre_commit_git_paths = std.string.join " " pre_commit_paths in
let guard_git_paths = std.string.join " " guard_paths in

(
  {
    meta = {
      name = "vein-pre-commit",
      description = "Diff-routed concurrent pre-commit DAG for OnixResearch/vein: native staged hygiene & pure-core ratchet shield, diff-routed octet-guard and mneme-check nodes, plus per-subtree cached pre_commit_hook and wave42_guard integration gates.",
      created = "2026-12-27T00:00:00Z",
      modified = "2026-12-28T00:00:00Z",
    },
    nodes = [
      root_shell_node classify "classify-staged" 0 180,
      shell_node hygiene "hygiene-shield" 260 0,
      route_node route_pre_commit "route-pre-commit" 220 120 "run_pre_commit",
      route_node route_guard "route-guard" 220 240 "run_guard",
      route_node route_octet "route-octet-guard" 220 360 "run_octet_guard",
      route_node route_mneme "route-mneme-check" 220 480 "run_mneme_check",
      shell_node check_pre_commit "pre-commit-hook-gate" 480 120,
      shell_node check_guard "guard-test-gate" 480 240,
      shell_node check_octet "octet-guard" 480 360,
      shell_node check_mneme "mneme-check" 480 480,
      {
        id = merge_settled,
        label = "merge-pre-commit-settled",
        x = 760,
        y = 180,
        input_ports = [
          { id = 200, label = "hygiene", type_tag = "string" },
          { id = 201, label = "pre_commit", type_tag = "string" },
          { id = 202, label = "guard", type_tag = "string" },
          { id = 203, label = "octet_guard", type_tag = "string" },
          { id = 204, label = "mneme_check", type_tag = "string" },
        ],
        output_ports = [
          { id = 209, label = "merged", type_tag = "string" },
        ],
      },
    ],
    edges = [
      { source = classify * 10 + 1, target = hygiene * 10 },
      { source = classify * 10 + 1, target = route_pre_commit * 10 },
      { source = classify * 10 + 1, target = route_guard * 10 },
      { source = classify * 10 + 1, target = route_octet * 10 },
      { source = classify * 10 + 1, target = route_mneme * 10 },
      { source = route_pre_commit * 10 + 1, target = check_pre_commit * 10 },
      { source = route_guard * 10 + 1, target = check_guard * 10 },
      { source = route_octet * 10 + 1, target = check_octet * 10 },
      { source = route_mneme * 10 + 1, target = check_mneme * 10 },
      { source = hygiene * 10 + 1, target = 200 },
      { source = check_pre_commit * 10 + 1, target = 201 },
      { source = check_guard * 10 + 1, target = 202 },
      { source = check_octet * 10 + 1, target = 203 },
      { source = check_mneme * 10 + 1, target = 204 },
    ],
    configs = [
      shell_config classify 30 [] m%"
        set -eu
        lattice pre-commit classify \
          --rule "pre_commit=%{pre_commit_scope}" \
          --rule "guard=%{guard_scope}" \
          --rule 'octet_core=crates/vein-core/src/:.rs' \
          --rule 'mneme_docs=*.mneme,*.adoc'
      "%,
      shell_config hygiene 30 [] m%"
        set -eu
        lattice pre-commit hygiene \
          --ban-host-paths \
          --ban-lock-ssh \
          --ban-secrets \
          --check-vault-policy \
          --ratchet-allow-clippy crates/vein-core/src \
          --ratchet-unsafe crates/vein-core/src
      "%,
      route_config route_pre_commit "run_pre_commit" "json_eq:/has_pre_commit=true",
      route_config route_guard "run_guard" "json_eq:/has_guard=true",
      route_config route_octet "run_octet_guard" "json_eq:/has_octet_core=true",
      route_config route_mneme "run_mneme_check" "json_eq:/has_mneme_docs=true",
      shell_config
        check_pre_commit
        300
        [
          {
            key = "LATTICE_CACHE_SCOPE",
            value = pre_commit_scope,
          },
        ]
        m%"
          set -eu
          if ! git diff --quiet -- %{pre_commit_git_paths}; then
            echo "pre-commit-hook-gate: unstaged working-tree edits detected in tested scope (stage or stash before committing)" >&2
            exit 1
          fi
          if [ -n "$(git ls-files --others --exclude-standard -- %{pre_commit_git_paths})" ]; then
            echo "pre-commit-hook-gate: untracked files detected in tested scope (stage or remove before committing)" >&2
            exit 1
          fi
          export CARGO_INCREMENTAL=0
          cargo test --locked -j 4 -p vein-cli --test pre_commit_hook
        "%,
      shell_config
        check_guard
        300
        [
          {
            key = "LATTICE_CACHE_SCOPE",
            value = guard_scope,
          },
        ]
        m%"
          set -eu
          if ! git diff --quiet -- %{guard_git_paths}; then
            echo "guard-test-gate: unstaged working-tree edits detected in tested scope (stage or stash before committing)" >&2
            exit 1
          fi
          if [ -n "$(git ls-files --others --exclude-standard -- %{guard_git_paths})" ]; then
            echo "guard-test-gate: untracked files detected in tested scope (stage or remove before committing)" >&2
            exit 1
          fi
          export CARGO_INCREMENTAL=0
          cargo test --locked -j 4 -p vein-cli --test wave42_guard
        "%,
      shell_config check_octet 60 [] m%"
        set -eu
        if ! command -v cargo-octet >/dev/null 2>&1; then
          echo "octet-guard: cargo-octet not found on PATH" >&2
          exit 1
        fi
        SOCK="/run/user/$(id -u)/octet-guardd.sock"
        tmp_dir="$(mktemp -d)"
        trap 'rm -rf "$tmp_dir"' EXIT
        git -c diff.renames=false diff --cached --name-only --no-renames --diff-filter=ACMT -- crates/vein-core/src > "$tmp_dir/files"
        checked=0
        while IFS= read -r rel; do
          [ -n "$rel" ] || continue
          case "$rel" in
            *.rs)
              blob="$tmp_dir/blob.rs"
              git show ":$rel" > "$blob"
              if [ -S "$SOCK" ]; then
                cargo-octet guard "$rel" --stdin --pure-core --daemon-socket "$SOCK" --fail-on-findings < "$blob"
              else
                cargo-octet guard "$rel" --stdin --pure-core --fail-on-findings < "$blob"
              fi
              checked=$((checked + 1))
              ;;
          esac
        done < "$tmp_dir/files"
        echo "octet-guard: PASS ($checked file(s) checked)"
      "%,
      shell_config check_mneme 60 [] m%"
        set -eu
        if ! command -v mneme >/dev/null 2>&1; then
          echo "mneme-check: mneme not found on PATH" >&2
          exit 1
        fi
        tmp_dir="$(mktemp -d)"
        trap 'rm -rf "$tmp_dir"' EXIT
        git -c diff.renames=false diff --cached --name-only --no-renames --diff-filter=ACMT > "$tmp_dir/files"
        staged_list="$tmp_dir/mneme_files"
        : > "$staged_list"
        while IFS= read -r rel; do
          [ -n "$rel" ] || continue
          case "$rel" in
            *.mneme|*.adoc)
              dest="$tmp_dir/staged/$rel"
              mkdir -p "$(dirname "$dest")"
              git show ":$rel" > "$dest"
              printf '%s\n' "$dest" >> "$staged_list"
              ;;
          esac
        done < "$tmp_dir/files"
        checked=0
        while IFS= read -r dest; do
          [ -n "$dest" ] || continue
          if [ -n "${MNEME_VAULT:-}" ] && [ -d "$MNEME_VAULT" ]; then
            mneme check --strict --json --vault "$MNEME_VAULT" "$dest"
          else
            mneme check --strict --json "$dest"
          fi
          checked=$((checked + 1))
        done < "$staged_list"
        echo "mneme-check: PASS ($checked file(s) checked)"
      "%,
      {
        node_id = merge_settled,
        kind = "merge",
        command = "",
        cwd = [],
        env = [],
        secret_env = [],
        http_method = "",
        url = "",
        headers = [],
        body = [],
        file_operation = "",
        file_path = "",
        file_content = [],
        overwrite = false,
        allowed_roots = [],
        timeout_secs = 0,
        pipe_stdin = false,
        condition_branches = [],
        merge_policy = "settled",
        merge_required_inputs = [
          "hygiene",
          "pre_commit",
          "guard",
          "octet_guard",
          "mneme_check",
        ],
      },
    ],
  } | Workflow
)
