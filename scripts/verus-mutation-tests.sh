#!/usr/bin/env bash
# Check that local application evidence depends on applying the intended writes.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"
mutation_dir="$(mktemp -d)"
trap 'rm -rf "$mutation_dir"' EXIT
cp -R "$ROOT/framework" "$ROOT/shared" "$mutation_dir/"
printf 'pub mod framework;\n' >"$mutation_dir/probe.rs"
run_verus --crate-type lib "$mutation_dir/probe.rs"

for mutation in omitted_apply wrong_batch; do
    cp "$ROOT/framework/commit.rs" "$mutation_dir/framework/commit.rs"
    python3 - "$mutation_dir/framework/commit.rs" "$mutation" <<'PY'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
call = "let witness = store.apply(task_id, writes);"
assert source.count(call) == 1
if sys.argv[2] == "omitted_apply":
    # Even an existing, unrelated witness cannot replace this application.
    source = source.replace("pub fn commit_effects_concurrent<S: CommitStore>(",
        "pub fn commit_effects_concurrent<S: CommitStore>(\n"
        "    unrelated: Tracked<StoreWitness<S::Value>>,")
    source = source.replace(call, "let witness = unrelated;")
else:
    source = source.replace(call, "let witness = store.apply(task_id, &Vec::new());")
path.write_text(source)
PY
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    if ! grep -q 'postcondition not satisfied' "$mutation_dir/output"; then
        cat "$mutation_dir/output" >&2
        exit 1
    fi
    echo "$mutation: rejected at the written-value postcondition"
done

# Replacing the worker's task writes must break its retained completion evidence.
cp -R "$ROOT/verified_rt" "$mutation_dir/"
printf 'pub mod framework;\npub mod verified_rt;\n' >"$mutation_dir/probe.rs"
python3 - "$mutation_dir/verified_rt/task.rs" <<'PY'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
call = "        &write_data,\n        Tracked(task_invariant_handles),"
assert source.count(call) == 1
path.write_text(source.replace(call, "        &Vec::new(),\n        Tracked(task_invariant_handles),"))
PY
# Restore the unmodified commit contract after the preceding mutations.
cp "$ROOT/framework/commit.rs" "$mutation_dir/framework/commit.rs"
if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
    echo "error: substituted task writes unexpectedly verified" >&2
    exit 1
fi
grep -q 'postcondition not satisfied' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
echo "substituted task writes: rejected at the worker postcondition"
