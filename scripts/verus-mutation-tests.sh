#!/usr/bin/env bash
# Check that local application evidence depends on applying the intended writes.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"
mutation_dir="$(mktemp -d)"
trap 'rm -rf "$mutation_dir"' EXIT
cp -R "$ROOT/framework" "$ROOT/shared" "$mutation_dir/"
printf 'pub mod framework;\n' >"$mutation_dir/probe.rs"
run_verus --crate-type lib "$mutation_dir/probe.rs"

for mutation in omitted_apply wrong_batch apply_after_advance stale_application; do
    cp "$ROOT/framework/commit.rs" "$mutation_dir/framework/commit.rs"
    python3 - "$mutation_dir/framework/commit.rs" "$mutation" <<'PY'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
call = "let witness = store.apply(task_id, writes, Tracked(&permits));"
assert source.count(call) == 1
if sys.argv[2] in ("omitted_apply", "stale_application"):
    # Even an existing, unrelated witness cannot replace this application.
    source = source.replace("pub fn commit_effects<S: CommitStore>(",
        "pub fn commit_effects<S: CommitStore>(\n"
        "    unrelated: Tracked<StoreWitness<S::Value>>,")
    source = source.replace(call, "let witness = unrelated;")
    if sys.argv[2] == "stale_application":
        start = source.index("pub fn commit_effects<S: CommitStore>(")
        contract = source.index("    requires\n", start)
        values = source[source.index("        // The witness describes", start):source.index("\n{", contract)]
        values = values[values.index("        forall|i: int|"):].replace("result.application()", "unrelated@")
        source = source[:contract] + source[contract:].replace("    requires\n",
            "    requires\n"
            "        unrelated@.matches(store.id(), task_id, writes@),\n"
            "        permits.advanced_from(unrelated@.input_permits()),\n" + values + "\n", 1)
elif sys.argv[2] == "wrong_batch":
    source = source.replace(call, "let witness = store.apply(task_id, &Vec::new(), Tracked(&permits));")
else:
    advance = "let advanced = commit_effects_ghost(Tracked(invariants), permits);"
    assert source.count(advance) == 1
    source = source.replace(call, "").replace(advance,
        advance + "\n    let witness = store.apply(task_id, writes, Tracked(&advanced));")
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
    echo "$mutation: rejected at the application postcondition"
done

cp -R "$ROOT/framework" "$ROOT/verified_rt" "$ROOT/verified_optimistic_rt" "$mutation_dir/"
printf 'pub mod framework; pub mod verified_rt; pub mod verified_optimistic_rt;\n' >"$mutation_dir/probe.rs"
run_verus --crate-type lib "$mutation_dir/probe.rs"
# Versioned storage must prove its returned versions, writes, and version increments.
for mutation in wrong_read_version skipped_write skipped_version_increment; do
    cp "$ROOT/framework/versioned_store.rs" "$mutation_dir/framework/versioned_store.rs"
    python3 - "$mutation_dir/framework/versioned_store.rs" "$mutation" <<'PY_STORAGE'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
old, new = {
    "wrong_read_version": ("Some(v) => v.value,", "Some(v) => INITIAL_VERSION,"),
    "skipped_write": ("self.entries.insert(object.id, Entry { value: Some(value), version });", ""),
    "skipped_version_increment": ("SeqNum { value: version + 1 }", "SeqNum { value: version }"),
}[sys.argv[2]]
assert source.count(old) == 1
path.write_text(source.replace(old, new))
PY_STORAGE
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'postcondition not satisfied|assertion failed' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    echo "$mutation: rejected by storage verification"
done
cp "$ROOT/framework/versioned_store.rs" "$mutation_dir/framework/versioned_store.rs"
# The relay must connect its concrete readiness bit to stored token ownership.
for mutation in publish_without_ready claim_without_clear; do
    cp "$ROOT/verified_rt/signal.rs" "$mutation_dir/verified_rt/signal.rs"
    python3 - "$mutation_dir/verified_rt/signal.rs" "$mutation" <<'PY_RELAY'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
old, new = {
    "publish_without_ready": ("store(true)", "store(false)"),
    "claim_without_clear": ("swap(false)", "swap(true)"),
}[sys.argv[2]]
assert source.count(old) == 1
path.write_text(source.replace(old, new))
PY_RELAY
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'invariant|assertion failed' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    echo "$mutation: rejected at the atomic ownership invariant"
done
cp "$ROOT/verified_rt/signal.rs" "$mutation_dir/verified_rt/signal.rs"

# An allocated ID must advance the counter beyond every issued ID.
cp "$ROOT/verified_rt/vdc/controller.rs" "$mutation_dir/verified_rt/vdc/controller.rs"
python3 - "$mutation_dir/verified_rt/vdc/controller.rs" <<'PY_COUNTER'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
assert source.count("self.next_id = id + 1;") == 1
path.write_text(source.replace("self.next_id = id + 1;", "self.next_id = id;"))
PY_COUNTER
if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
    echo "error: repeated task ID unexpectedly verified" >&2
    exit 1
fi
grep -q 'postcondition not satisfied' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
echo "repeated task ID: rejected at the allocation postcondition"
cp "$ROOT/verified_rt/vdc/controller.rs" "$mutation_dir/verified_rt/vdc/controller.rs"

for mutation in wrong_cell_object wrong_claim_key; do
    cp "$ROOT/verified_rt/vdc/controller.rs" "$mutation_dir/verified_rt/vdc/controller.rs"
    python3 - "$mutation_dir/verified_rt/vdc/controller.rs" "$mutation" <<'PY_CELL'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
old, new = {
    "wrong_cell_object": ("AuthorityCell::new(slot.0,", "AuthorityCell::new(ObjId { id: 0 },"),
    "wrong_claim_key": ("self.map.remove(&slot.0)", "self.map.remove(&ObjId { id: 0 })"),
}[sys.argv[2]]
assert source.count(old) == 1
path.write_text(source.replace(old, new))
PY_CELL
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'postcondition not satisfied|precondition not satisfied|assertion failed' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    echo "$mutation: rejected by the cell-storage contract"
done
cp "$ROOT/verified_rt/vdc/controller.rs" "$mutation_dir/verified_rt/vdc/controller.rs"

for mutation in wrong_predecessor unrecorded_terminal missing_registry_agreement; do
    cp "$ROOT/verified_rt/vdc/cells.rs" "$mutation_dir/verified_rt/vdc/cells.rs"
    python3 - "$mutation_dir/verified_rt/vdc/cells.rs" "$mutation" <<'PY_REGISTRATION'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
old, new = {
    "wrong_predecessor": ("(obj, version),\n                );", "(obj, version.next_exec()),\n                );"),
    "unrecorded_terminal": ("state.claim_terminal(obj_id);", ""),
    "missing_registry_agreement": ("old(self).cells_match(*old(state)),", "true,"),
}[sys.argv[2]]
assert source.count(old) == 1
path.write_text(source.replace(old, new))
PY_REGISTRATION
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'postcondition not satisfied|precondition not satisfied|assertion failed' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    echo "$mutation: rejected by registration verification"
done
cp "$ROOT/verified_rt/vdc/cells.rs" "$mutation_dir/verified_rt/vdc/cells.rs"

for mutation in missing_read skipped_validation fabricated_current_version discarded_reads cleared_reads \
    stale_retry_reads stale_retry_writes stale_retry_result wrong_execution_task missing_completion \
    skipped_advance skipped_write; do
    cp "$ROOT/verified_optimistic_rt/mod.rs" "$mutation_dir/verified_optimistic_rt/mod.rs"
    cp "$ROOT/verified_optimistic_rt/speculation.rs" "$mutation_dir/verified_optimistic_rt/speculation.rs"
    cp "$ROOT/verified_optimistic_rt/validation.rs" "$mutation_dir/verified_optimistic_rt/validation.rs"
    python3 - "$mutation_dir/verified_optimistic_rt" "$mutation" <<'PY_MUTATION'
from pathlib import Path
import sys
root = Path(sys.argv[1])
mutation = sys.argv[2]
retry = "Ok((_, replacement)) => replacement,"
mutations = {
    "missing_read": ("speculation.rs", "self.reads.push((object, version));", ""),
    "skipped_validation": ("mod.rs", "if !validate_reads(&store, &speculation.reads)", "if false"),
    "fabricated_current_version": ("validation.rs", "store.version(&read.0)", "read.1"),
    "discarded_reads": ("speculation.rs", "Speculation { reads: view.reads,", "Speculation { reads: Vec::new(),"),
    "cleared_reads": ("speculation.rs", "let ghost returned = output;", "view.reads = Vec::new();\n    let ghost returned = output;"),
    "wrong_execution_task": ("speculation.rs", "task_id: task_id@,", "task_id: task_id@ + 1,"),
    "missing_completion": ("mod.rs", "executions.tracked_push(execution.get());", ""),
    "skipped_advance": ("mod.rs", "store.advance(object);", ""),
    "skipped_write": ("mod.rs", "store.write(object, value);", ""),
}
for field in ("reads", "writes", "result"):
    mutations[f"stale_retry_{field}"] = ("mod.rs", retry,
        f"Ok((_, mut replacement)) => {{ replacement.{field} = speculation.{field}; replacement }},")
filename, before, after = mutations[mutation]
path = root / filename
source = path.read_text()
assert source.count(before) == (2 if mutation == "skipped_validation" else 1), mutation
path.write_text(source.replace(before, after))
PY_MUTATION
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'postcondition not satisfied|assertion failed|invariant not satisfied' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    echo "$mutation: rejected"
done

cp "$ROOT/verified_optimistic_rt/mod.rs" "$mutation_dir/verified_optimistic_rt/mod.rs"
cp "$ROOT/verified_optimistic_rt/speculation.rs" "$mutation_dir/verified_optimistic_rt/speculation.rs"

# Read validation must compare each recorded version.
mkdir -p "$mutation_dir/tests/verus"
cp "$ROOT/tests/verus/optimistic_read_versions.rs" "$mutation_dir/tests/verus/"
python3 - "$mutation_dir/verified_optimistic_rt/validation.rs" <<'PY_OBSERVATION'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
comparison = "(#[trigger] reads[i]).1 == head_version(versions, reads[i].0).value"
assert source.count(comparison) == 1
path.write_text(source.replace(comparison, "(#[trigger] reads[i]).1 == reads[i].1"))
PY_OBSERVATION
if run_verus --crate-type lib "$mutation_dir/tests/verus/optimistic_read_versions.rs" >"$mutation_dir/output" 2>&1; then
    echo "error: ignored read version unexpectedly verified" >&2
    exit 1
fi
grep -q 'assertion failed' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
echo "ignored read version: rejected"
cp "$ROOT/verified_optimistic_rt/validation.rs" "$mutation_dir/verified_optimistic_rt/validation.rs"

# Keep the replacement helper verified, but expose only the ghost advancement contract.
# Callers must reject that contract even when the helper's implementation applies writes.
# This checks the proof obligation independently of private fields and Rust type errors.
python3 - "$mutation_dir/framework/commit.rs" <<'PY_HELPER'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
helper = """
verus! {
pub fn version_only_commit<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<&Seq<Arc<ObjInvariant>>>,
    permits: PermitList,
) -> (result: CommittedEffects<S::Value>)
    requires
        permits.wf(),
        write_data_objs(writes@).subset_of(permits.objs()),
        permits.no_overflow(),
        permits_match_invariants(*invariants, permits),
    ensures
        result.permits().advanced_from(permits),
{
    commit_effects(store, task_id, writes, Tracked(invariants), permits)
}
}
"""
path.write_text(source + helper)
PY_HELPER
run_verus --crate-type lib "$mutation_dir/probe.rs"
for caller in verified_rt/task.rs; do
    for mutation in version_only wrong_batch wrong_task; do
        cp "$ROOT/verified_rt/task.rs" "$mutation_dir/verified_rt/task.rs"
        python3 - "$mutation_dir/$caller" "$mutation" <<'PY_CALLER'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
commit_fn = "commit_effects"
start = source.index("let committed = " + commit_fn + "(")
end = source.index("\n", source.index(");", start))
call = source[start:end]
if sys.argv[2] == "version_only":
    replacement = call.replace(commit_fn + "(", "crate::framework::commit::version_only_commit(")
elif sys.argv[2] == "wrong_batch":
    writes = "&write_data," if "&write_data," in call else "&speculation.writes,"
    replacement = call.replace(writes, "&Vec::new(),")
else:
    task = "        task_id," if "        task_id," in call else "            i as u64,"
    replacement = call.replace(task, task.replace("task_id", "u64::MAX").replace("i as u64", "u64::MAX"))
assert replacement != call
path.write_text(source[:start] + replacement + source[end:])
PY_CALLER
        if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
            echo "error: $caller $mutation unexpectedly verified" >&2
            exit 1
        fi
        grep -q 'precondition not satisfied' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
        echo "$caller $mutation: rejected at the application precondition"
    done
done

# Workers cannot construct completion without passing the application check.
cp "$ROOT/verified_optimistic_rt/mod.rs" "$mutation_dir/verified_optimistic_rt/mod.rs"
python3 - "$ROOT/verified_rt/task.rs" "$mutation_dir/verified_rt/task.rs" <<'PY_COMPLETION'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
start = source.index("let completion = publish_successor_cells(")
end = source.index(");", start) + 2
replacement = "let completion = Tracked(TaskCompletion { task_id });"
Path(sys.argv[2]).write_text(source[:start] + replacement + source[end:])
PY_COMPLETION
if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
    echo "error: fabricated completion unexpectedly verified" >&2
    exit 1
fi
grep -Eq 'constructor for an opaque datatype|are private' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
echo "fabricated completion: rejected"
