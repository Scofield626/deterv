# Verified Deterministic Execution (`sync/`)

Concurrent `{await; exec; notify}` execution refines a strict sequential
reference model. The proof architecture separates a **reusable framework**
from application-specific instantiation.

## Reusable Framework (application-agnostic)

1. **`sync_sm.rs`** — Tokenized state machine (`SyncSM`) with three
   transitions: `register_next_key`, `register_task_deps`,
   `complete_and_signal`. Plus the `ready_to_execute` predicate.

1. **`sync_api.rs`** — `VerifiedSyncExec` struct composing runtime adapters
   with ghost tokens. Two Hoare-triple operations:

   - `schedule` — full lifecycle with body callback
   - `schedule_when_ready` — proof-only execution gate

Anyone verifying `{await; exec; notify}` deterministic execution can
reuse these two modules directly.

## VDC-Specific Instantiation

3. **`vdc_register.rs`** — Multi-object versioned dependency registration
   (`register_objects`), bridging `get_prior_deps` to sync transitions.

1. **`refines_spec.rs`** — Refinement bridge connecting `SyncSM::State` to
   existing determinism theorem via abstraction functions.

## Supporting

5. **`runtime_adapters.rs`** — Trusted boundary (`#[verifier::external_body]`)
1. **`harness.rs`** — Usage examples and interleaving safety checks

## Hoare Triple Summary

### `schedule(task_id, deps, next_keys, body)`

```text
{ token_coherent(self)
  /\ !task_predecessors.contains_key(task_id)
  /\ forall k in deps: notify_state[k] = Signaled
  /\ forall k in next_keys: notify_state.contains_key(k) }
  schedule(...)
{ token_coherent(self) /\ task_id in completed_tasks
  /\ forall k in next_keys: notify_state[k] = Signaled }
```

### `schedule_when_ready(task_id, next_keys)` (proof-only)

```text
{ token_coherent(self)
  /\ ready_to_execute(task_id)
  /\ forall k in next_keys: notify_state.contains_key(k) }
  schedule_when_ready(...)
{ token_coherent(self) /\ task_id in completed_tasks
  /\ forall k in next_keys: notify_state[k] = Signaled }
```

### `register_objects(task_id, obj_versions, ...)` (VDC-specific)

```text
{ token_coherent(self) /\ obj_versions.len() > 0 /\ max_seq_num < u64::MAX }
  register_objects(...)
{ token_coherent(self) /\ get_prior_deps_post(old_map, new_map, ...) }
```
