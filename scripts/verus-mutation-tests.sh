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
for mutation in missing_read stale_accept missing_changed discarded_reads cleared_reads \
    stale_retry_reads stale_retry_writes stale_retry_result wrong_execution_prefix missing_completion missing_application; do
    cp "$ROOT/verified_optimistic_rt/mod.rs" "$mutation_dir/verified_optimistic_rt/mod.rs"
    cp "$ROOT/verified_optimistic_rt/attempt.rs" "$mutation_dir/verified_optimistic_rt/attempt.rs"
    python3 - "$mutation_dir/verified_optimistic_rt" "$mutation" <<'PY_MUTATION'
from pathlib import Path
import sys
root = Path(sys.argv[1])
mutation = sys.argv[2]
retry = """Ok((retried, replacement)) => {
                    assert(retried == input[i as int]);
                    replacement"""
mutations = {
    "missing_read": ("attempt.rs", "self.reads.insert(object.id);", ""),
    "stale_accept": ("mod.rs", "if stale(&attempt.reads, &changed)", "if false"),
    "missing_changed": ("mod.rs", "changed.insert(write.0.id);", ""),
    "discarded_reads": ("attempt.rs", "Attempt { reads: view.reads,", "Attempt { reads: HashSet::new(),"),
    "cleared_reads": ("attempt.rs", "let ghost returned = output;", "view.reads = HashSet::new();\n    let ghost returned = output;"),
    "wrong_execution_prefix": ("attempt.rs", "log_prefix_len: ticket@.element().1,", "log_prefix_len: ticket@.element().1 + 1,"),
    "missing_completion": ("mod.rs", "accepted.tracked_push(attempt.execution.get());", ""),
    "missing_application": ("mod.rs", "applications.tracked_push(witness);", ""),
}
for field in ("reads", "writes", "result"):
    mutations[f"stale_retry_{field}"] = ("mod.rs", retry,
        retry.replace("retried, replacement", "retried, mut replacement")
        .replace("                    replacement", f"                    replacement.{field} = attempt.{field};\n                    replacement"))
filename, before, after = mutations[mutation]
path = root / filename
source = path.read_text()
assert source.count(before) == 1, mutation
path.write_text(source.replace(before, after))
PY_MUTATION
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'postcondition not satisfied|assertion failed|invariant not satisfied' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    echo "$mutation: rejected"
done

cp "$ROOT/verified_optimistic_rt/attempt.rs" "$mutation_dir/verified_optimistic_rt/attempt.rs"

# Keep the replacement helper verified, but expose only the ghost advancement contract.
# Callers must reject that contract even when the helper's implementation applies writes.
# This checks the proof obligation independently of private fields and Rust type errors.
cp "$ROOT/verified_optimistic_rt/mod.rs" "$mutation_dir/verified_optimistic_rt/mod.rs"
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
for caller in verified_rt/task.rs verified_optimistic_rt/mod.rs; do
    for mutation in ghost_only version_only wrong_batch wrong_task; do
        cp "$ROOT/verified_rt/task.rs" "$mutation_dir/verified_rt/task.rs"
        cp "$ROOT/verified_optimistic_rt/mod.rs" "$mutation_dir/verified_optimistic_rt/mod.rs"
        cp "$ROOT/verified_optimistic_rt/phase.rs" "$mutation_dir/verified_optimistic_rt/phase.rs"
        python3 - "$mutation_dir/$caller" "$mutation" <<'PY_CALLER'
from pathlib import Path
import sys
path = Path(sys.argv[1])
source = path.read_text()
commit_fn = "commit_effects" if "&write_data," in source else "commit_transaction"
start = source.index("let committed = " + commit_fn + "(")
end = source.index("\n", source.index(");", start))
call = source[start:end]
if commit_fn == "commit_transaction" and sys.argv[2] == "version_only":
    # Preserve the epoch transition and weaken only its application guarantees.
    phase = path.with_name("phase.rs")
    contract = phase.read_text()
    application = contract.index("        out.matches(store.id(), task_id, writes@),")
    body = contract.index("\n{", application)
    phase.write_text(contract[:application] + contract[body:])
    sys.exit(0)
if commit_fn == "commit_transaction" and sys.argv[2] == "wrong_task":
    # Test application release without failing the existing phase precondition.
    task = "Ghost(i as u64)"
    assert source.count(task) == 1
    path.write_text(source.replace(task, "Ghost(u64::MAX)"))
    sys.exit(0)
if sys.argv[2] == "ghost_only":
    args = "Tracked(&authority_handles), permits" if "&write_data," in call else "Tracked(&invariants), txn_permits"
    replacement = "let committed = crate::framework::commit::commit_effects_ghost(" + args + ");"
elif sys.argv[2] == "version_only":
    replacement = call.replace(commit_fn + "(", "crate::framework::commit::version_only_commit(")
elif sys.argv[2] == "wrong_batch":
    writes = "&write_data," if "&write_data," in call else "&attempt.writes,"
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
        if [[ "$mutation" == ghost_only ]]; then
            grep -Eq 'no method named .(permits|release).' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
            echo "$caller $mutation: rejected because bare permits lack application evidence"
        else
            grep -q 'precondition not satisfied' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
            echo "$caller $mutation: rejected at the application precondition"
        fi
    done
done

# Workers cannot fabricate or reuse completion after the value type is hidden.
cp "$ROOT/verified_optimistic_rt/mod.rs" "$mutation_dir/verified_optimistic_rt/mod.rs"
for mutation in fabricated_completion reused_completion; do
    python3 - "$ROOT/verified_rt/task.rs" "$mutation_dir/verified_rt/task.rs" "$mutation" <<'PY_COMPLETION'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
if sys.argv[3] == "fabricated_completion":
    start = source.index("let completion = publish_successor_cells(")
    end = source.index(");", start) + 2
    replacement = "let completion = Tracked(TaskCompletion { store_id: store.id(), task_id, controller: vdc.id() });"
    source = source[:start] + replacement + source[end:]
else:
    call = "    (value, completion)\n"
    assert source.count(call) == 1
    source = source.replace(call, "    let tracked _used = completion.get();\n" + call)
Path(sys.argv[2]).write_text(source)
PY_COMPLETION
    if run_verus --crate-type lib "$mutation_dir/probe.rs" >"$mutation_dir/output" 2>&1; then
        echo "error: $mutation unexpectedly verified" >&2
        exit 1
    fi
    if [[ "$mutation" == fabricated_completion ]]; then
        grep -Eq 'constructor for an opaque datatype|are private' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    else
        grep -q 'use of moved value' "$mutation_dir/output" || { cat "$mutation_dir/output"; exit 1; }
    fi
    echo "$mutation: rejected"
done
