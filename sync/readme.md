# VerusSync Architecture (`sync/`)

Verified deterministic execution: concurrent VDC execution refines
a strict sequential reference model.

## Three Layers

1. **Protocol** (`vdc_sm.rs`) — tokenized state machine + readiness predicate
1. **API** (`vdc_api.rs`) — struct, constructors, three Hoare-triple operations
1. **Refinement** (`refines_spec.rs`) — bridge to existing determinism theorem

Supporting:

- `runtime_adapters.rs` — trusted boundary (`#[verifier::external_body]`)
- `harness.rs` — usage examples and interleaving safety checks

## Hoare Triple Summary

### `register_objects(task_id, obj_versions, ignore_prior, ignore_next)`

```text
{ token_coherent(self) /\ obj_versions.len() > 0 /\ max_seq_num < u64::MAX }
  register_objects(...)
{ token_coherent(self) /\ get_prior_deps_post(old_map, new_map, ...) }
```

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

## Reading Order

1. `vdc_sm.rs` — protocol state machine + readiness predicate
1. `vdc_api.rs` — struct, constructors, three {P} op {Q} operations
1. `refines_spec.rs` — bridge to existing determinism theorem
1. `runtime_adapters.rs` — trusted boundary details
1. `harness.rs` — usage examples and interleaving checks

## Verification Command

From repository root:

```bash
verus --crate-type lib mod.rs
```
