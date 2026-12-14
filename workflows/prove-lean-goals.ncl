# Typed Lattice DAG: Closed-Loop Fleet Verified Theorem Retrieval & Lean 4 Goal Synthesis
#   build-verified-fleet-index -> retrieve-proof-templates -> verify-candidate-proofs -> extract-and-republish-index
#
# Validate:  lattice import --check workflows/prove-lean-goals.ncl
# Import:    lattice import workflows/prove-lean-goals.ncl
# Run:       lattice run prove-lean-goals --allow-local-effects \
#              --env VERIFIED_REPOS="proofs" \
#              --env TARGET_REPO="$HOME/git/OnixResearch/my-lean-repo" \
#              --env GOAL_FILE="$HOME/git/OnixResearch/my-lean-repo/lean/Goals.lean" \
#              --env CANDIDATE_EDITS_JSON="target/prove-lean-goals/candidate-edits.json" \
#              --env SHARED_LEAN_MODULE="lean/VeinShared.lean" \
#              --env PROVE_OUT="target/prove-lean-goals" \
#              --env VEIN_BIN="vein"
let Port = (import "./shared.ncl").Port in
let Node = (import "./shared.ncl").Node in
let Edge = (import "./shared.ncl").Edge in
let EnvVar = (import "./shared.ncl").EnvVar in
let SecretEnvVar = (import "./shared.ncl").SecretEnvVar in
let NodeConfig = (import "./shared.ncl").NodeConfig in
let Meta = (import "./shared.ncl").Meta in
let Workflow = (import "./shared.ncl").Workflow in
let shell_node = (import "./shared.ncl").shell_node in
let chain = (import "./shared.ncl").chain in

let prove_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "VERIFIED_REPOS", value = "proofs" },
  { key = "TARGET_REPO", value = "." },
  { key = "PROVE_OUT", value = "target/prove-lean-goals" },
  { key = "GOAL_FILE", value = "" },
  { key = "LEAN_ELAB_JSON", value = "" },
  { key = "CANDIDATE_EDITS_JSON", value = "" },
  { key = "SHARED_LEAN_MODULE", value = "lean/VeinShared.lean" },
  { key = "MIN_TOKENS", value = "6" },
] in

let shell_config = (import "./shared.ncl").shell_config_with prove_env false in

let build_verified_fleet_index = 1 in
let retrieve_proof_templates = 2 in
let verify_candidate_proofs = 3 in
let extract_and_republish_index = 4 in

(
  {
    meta = {
      name = "prove-lean-goals",
      description = "Closed-loop Lean 4 goal-synthesis pipeline: build a verified fleet theorem index across standalone proof directories and Lake repos, retrieve sound proof_template + proof_guidance hints via vein mcp, kernel-verify candidate proof edits with zero-sorry rollback, and hoist shared lemmas before republishing the fleet index.",
      created = "2026-12-14T03:05:00Z",
      modified = "2026-12-14T03:05:00Z",
    },
    nodes = [
      shell_node build_verified_fleet_index "build-verified-fleet-index",
      shell_node retrieve_proof_templates "retrieve-proof-templates",
      shell_node verify_candidate_proofs "verify-candidate-proofs",
      shell_node extract_and_republish_index "extract-and-republish-index",
    ],
    edges = [
      chain build_verified_fleet_index retrieve_proof_templates,
      chain retrieve_proof_templates verify_candidate_proofs,
      chain verify_candidate_proofs extract_and_republish_index,
    ],
    configs = [
      # 1. Build a verified Lean fleet index across standalone .lean proof dirs, Lake repos,
      #    and optional elaborated Lean.Expr JSON exports.
      shell_config build_verified_fleet_index 900 m%"
        set -eu
        mkdir -p "$PROVE_OUT"
        INDEX_OUT="$PROVE_OUT/verified-fleet-index.json"
        set -f
        set --
        for ELAB in ${LEAN_ELAB_JSON:-}; do
          if [ -s "$ELAB" ]; then
            set -- "$@" --lean-elab-json "$ELAB"
          fi
        done
        REPO_COUNT=0
        for REPO in ${VERIFIED_REPOS:-}; do
          if [ -e "$REPO" ]; then
            set -- "$@" "$REPO"
            REPO_COUNT=$((REPO_COUNT + 1))
          fi
        done
        if [ "$REPO_COUNT" -eq 0 ] && [ "$#" -eq 0 ]; then
          printf 'build-verified-fleet-index: VERIFIED_REPOS and LEAN_ELAB_JSON are both empty\n' >&2
          exit 1
        fi
        "$VEIN_BIN" --json --lang lean --min-tokens "${MIN_TOKENS:-6}" --build-fleet-index "$INDEX_OUT" "$@" > "$PROVE_OUT/fleet-index-summary.json"
        printf 'fleet_index=%s\n' "$INDEX_OUT"
      "%,
      # 2. Query `vein mcp` (`vein_find_similar`, language=lean, unit_filter=statement) for goals
      #    in $GOAL_FILE and save sound proof_template + proof_guidance hints (dropping sound:false).
      shell_config retrieve_proof_templates 600 m%%"
        set -eu
        mkdir -p "$PROVE_OUT"
        INDEX_OUT="$PROVE_OUT/verified-fleet-index.json"
        RETRIEVED_OUT="$PROVE_OUT/retrieved-templates.json"
        if [ -z "${GOAL_FILE:-}" ] || [ ! -f "$GOAL_FILE" ]; then
          printf '{"goal_file":null,"fleet_index":"%s","results":[],"filtered_unsound_count":0}\n' "$INDEX_OUT" > "$RETRIEVED_OUT"
          printf 'retrieved=skipped\n'
          exit 0
        fi
        python3 - "$VEIN_BIN" "$INDEX_OUT" "$GOAL_FILE" "$RETRIEVED_OUT" "${MIN_TOKENS:-6}" <<'PY'
import json
import subprocess
import sys

vein_bin, index_path, goal_path, out_path, min_tokens_raw = sys.argv[1:6]
with open(goal_path, "r", encoding="utf-8") as fh:
    snippet = fh.read()

req = {
    "jsonrpc": "2.0",
    "id": 1,
    "method": "tools/call",
    "params": {
        "name": "vein_find_similar",
        "arguments": {
            "snippet": snippet,
            "language": "lean",
            "unit_filter": "statement",
            "fleet_index": index_path,
            "min_tokens": int(min_tokens_raw),
        },
    },
}
proc = subprocess.run(
    [vein_bin, "mcp"],
    input=json.dumps(req) + "\n",
    text=True,
    capture_output=True,
    check=False,
)
if proc.returncode != 0:
    sys.stderr.write(proc.stderr)
    sys.exit(proc.returncode)

lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
if not lines:
    sys.stderr.write("retrieve-proof-templates: empty response from vein mcp\n")
    sys.exit(1)
resp = json.loads(lines[0])
result = resp.get("result", {})
if result.get("isError"):
    sys.stderr.write(result["content"][0]["text"] + "\n")
    sys.exit(1)

payload = json.loads(result["content"][0]["text"])
sound_results = []
filtered_unsound = 0
for item in payload.get("results", []):
    guidance = item.get("proof_guidance") or {}
    if guidance.get("sound") is True:
        sound_results.append(item)
    else:
        filtered_unsound += 1

out = {
    "goal_file": goal_path,
    "fleet_index": index_path,
    "unit_filter": payload.get("unit_filter", "statement"),
    "fleet_index_matches": payload.get("fleet_index_matches", 0),
    "result_count": len(sound_results),
    "filtered_unsound_count": filtered_unsound,
    "results": sound_results,
}
with open(out_path, "w", encoding="utf-8") as fh:
    json.dump(out, fh, indent=2, sort_keys=True)
    fh.write("\n")
PY
        printf 'retrieved=%s\n' "$RETRIEVED_OUT"
      "%%,
      # 3. Verify candidate proof edits with Lean 4 kernel check + zero-sorry/admit/axiom guard,
      #    or run standalone `lake build` / `lean` verification on $TARGET_REPO.
      shell_config verify_candidate_proofs 1800 m%"
        set -eu
        mkdir -p "$PROVE_OUT"
        export PATH="$HOME/.elan/bin:$PATH"
        if [ -n "${CANDIDATE_EDITS_JSON:-}" ] && [ -f "$CANDIDATE_EDITS_JSON" ]; then
          "$VEIN_BIN" --json --apply-edits "$CANDIDATE_EDITS_JSON" --verify-lake "$TARGET_REPO" > "$PROVE_OUT/verify-candidates.json"
          printf 'verified=edits:%s\n' "$PROVE_OUT/verify-candidates.json"
        elif [ -f "$TARGET_REPO/lakefile.lean" ] || [ -f "$TARGET_REPO/lakefile.toml" ]; then
          (cd "$TARGET_REPO" && lake build)
          printf 'verified=lake:%s\n' "$TARGET_REPO"
        else
          CHECKED=0
          for LEAN_FILE in $(find "$TARGET_REPO" -type f -name '*.lean' | sort); do
            lean "$LEAN_FILE"
            CHECKED=$((CHECKED + 1))
          done
          printf 'verified=lean:%s(%s)\n' "$TARGET_REPO" "$CHECKED"
        fi
      "%,
      # 4. Hoist newly verified duplicate lemmas/tactic macros into $SHARED_LEAN_MODULE with
      #    kernel bisection rollback, then republish $PROVE_OUT/verified-fleet-index.json.
      shell_config extract_and_republish_index 1800 m%"
        set -eu
        mkdir -p "$PROVE_OUT"
        export PATH="$HOME/.elan/bin:$PATH"
        "$VEIN_BIN" --json --lang lean --blocks --parameterize --extract-lean "$SHARED_LEAN_MODULE" --apply --verify-lake "$TARGET_REPO" > "$PROVE_OUT/lean-extract.json"
        INDEX_OUT="$PROVE_OUT/verified-fleet-index.json"
        set -f
        set --
        for ELAB in ${LEAN_ELAB_JSON:-}; do
          if [ -s "$ELAB" ]; then
            set -- "$@" --lean-elab-json "$ELAB"
          fi
        done
        for REPO in ${VERIFIED_REPOS:-} "$TARGET_REPO"; do
          if [ -e "$REPO" ]; then
            set -- "$@" "$REPO"
          fi
        done
        "$VEIN_BIN" --json --lang lean --min-tokens "${MIN_TOKENS:-6}" --build-fleet-index "$INDEX_OUT" "$@" > "$PROVE_OUT/fleet-index-republish.json"
        printf 'republished_index=%s\n' "$INDEX_OUT"
      "%,
    ],
  }
) | Workflow
