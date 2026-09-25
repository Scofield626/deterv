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
    cp "$ROOT/framework/concurrent_boundary.rs" "$mutation_dir/framework/concurrent_boundary.rs"
    python3 - "$mutation_dir/framework/concurrent_boundary.rs" "$mutation" <<'PY'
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
