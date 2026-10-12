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
    source = source.replace("pub fn commit_effects<S: CommitStore>(",
        "pub fn commit_effects<S: CommitStore>(\n"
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

cp -R "$ROOT/framework" "$ROOT/verified_rt" "$ROOT/verified_optimistic_rt" "$mutation_dir/"
printf 'pub mod framework; pub mod verified_rt; pub mod verified_optimistic_rt;\n' >"$mutation_dir/probe.rs"
run_verus --crate-type lib "$mutation_dir/probe.rs"
for mutation in missing_read stale_accept missing_changed wrong_execution_prefix; do
    source_file=mod.rs
    if [[ "$mutation" == missing_read || "$mutation" == wrong_execution_prefix ]]; then
        source_file=attempt.rs
    fi
    cp "$ROOT/verified_optimistic_rt/mod.rs" "$mutation_dir/verified_optimistic_rt/mod.rs"
    cp "$ROOT/verified_optimistic_rt/attempt.rs" "$mutation_dir/verified_optimistic_rt/attempt.rs"
    python3 - "$ROOT/verified_optimistic_rt/$source_file" "$mutation_dir/verified_optimistic_rt/$source_file" "$mutation" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
before, after = {
    "missing_read": ("self.reads.insert(object.id);", ""),
    "wrong_execution_prefix": ("log_prefix_len: ticket@.element().1", "log_prefix_len: ticket@.element().1 + 1"),
    "stale_accept": ("if stale(&attempt.reads, &changed)", "if false"),
    "missing_changed": ("changed.insert(write.0.id);", ""),
}[sys.argv[3]]
assert source.count(before) == 1
Path(sys.argv[2]).write_text(source.replace(before, after))
PY
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'postcondition not satisfied|assertion failed|invariant not satisfied' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    echo "$mutation: rejected"
done
