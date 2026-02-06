# VerusSync Architecture (`sync/`)

This directory is the transition-backed verification track for deterministic
execution of the dependency controller. It composes:

1. A VerusSync protocol state machine.
1. A core verified wrapper over trusted runtime adapters.
1. A canonical Hoare-triple API with three operations.
1. A tool-agnostic scheduling contract layer (readiness predicate + permit).
1. Scheduler-specific readiness lemmas (notify/await today).
1. A refinement bridge back to existing spec theorems.
1. Harnesses that exercise representative interleavings.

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

## Layered Composition

### Layer 0: Shared Domain + Existing Spec Theorems

Inputs reused from the rest of the codebase:

- `types.rs`: `ObjId`, `SeqNum`, `ObjKey`, `TaskId`, `NotifyState`.
- `get_prior_deps.rs`: reference postcondition shape (`get_prior_deps_post`) and helper lemmas.
- `task_ordering.rs`: ordering model (`TaskState`) and ordering-preservation lemmas.
- `next_writer.rs`, `refinement.rs`, `lifting.rs`, `sequential_model.rs`: existing refinement/determinism theorem path.

`sync/` does not replace these; it connects executable code to them.

### Layer 1: Protocol Transition Semantics (`sync/vdc_sm.rs`)

`VdcSM` is the authoritative transition model via `tokenized_state_machine!`.

State fields:

- `initial_version: SeqNum`
- `next_writer: Map<ObjKey, TaskId>`
- `notify_state: Map<ObjKey, NotifyState>`
- `task_predecessors: Map<TaskId, Set<ObjKey>>`
- `completed_tasks: Set<TaskId>`

Transitions:

- `register_next_key(task_id, key)`
- `register_task_deps(task_id, deps)`
- `complete_and_signal(task_id, next_keys)`

Reusable sync predicates:

- `ordering_preserved(s)`
- `next_writer_extends(old, new)`

### Layer 2: Trusted Runtime Boundary (`sync/runtime_adapters.rs`)

Adapters isolate unverified runtime internals from protocol proofs:

- `TrustedMapAdapter`
- `TrustedNotifyAdapter`

Each `#[verifier::external_body]` method carries an `ensures` clause documenting
the assumed contract. Correctness depends on the runtime honouring these.

### Layer 3: Core Verified Wrapper (`sync/vdc_core.rs`)

`VerifiedVdcExec` is the main composition point:

- Runtime handles: `map_rt`, `notify_rt` (fields are `pub(crate)`).
- Ghost state ownership: `inst` + tracked tokens for all `VdcSM` fields.
- Consistency invariant: `token_coherent()`.
- Constructors: `initialize_for_proof`, `initialize_for_exec`.
- Private transition wrappers and multi-object helpers.

### Layer 4: Canonical Hoare-Triple API (`sync/hoare_api.rs`)

Three operations with explicit `{P} op {Q}` doc comments:

- `register_objects` — proof + exec versions
- `schedule` — exec with body callback
- `schedule_when_ready` — proof-only execution gate

### Layer 5: Tool-Agnostic Scheduling Contract (`sync/schedule_contract.rs`)

Execution gate independent of scheduler mechanism:

- `ready_to_execute(exec, task_id)` — readiness predicate
- `ExecutionPermit` — tracked proof capability
- Permit-based API: acquire permit from readiness, finish/signal with permit

### Layer 5b: Scheduler-Specific Readiness (`sync/scheduler_notify_await.rs`)

Proves notify/await satisfies the generic readiness contract:

- `lemma_notify_await_establishes_ready_from_maps`
- `lemma_notify_await_establishes_ready_in_sync_state`

### Layer 6: Refinement Bridge (`sync/refines_spec.rs`)

Connects `VdcSM::State` to existing spec abstractions:

- `abs_dep_controller(s) -> DependencyControllerSpec`
- `abs_task_state(s) -> TaskState`
- Transition correspondence, monotonicity, and ordering-preservation lemmas
- `lemma_sync_state_reuses_existing_refinement_path` — reuses determinism theorem

### Layer 7: Scenario Harnesses (`sync/harness.rs`)

Harnesses grouped by category:

- **A. Transition sanity**: raw state-machine transitions
- **B. register_objects**: parametric, concrete, ignore-flag variants
- **C. schedule**: exec with body callback
- **D. schedule_when_ready**: proof-only with notify/await readiness
- **E. Interleaving safety**: same-object ordering, overlapping write sets, independence

## Reading Order

1. `sync/vdc_sm.rs` (protocol semantics)
1. `sync/vdc_core.rs` (struct + private transitions)
1. `sync/hoare_api.rs` (canonical {P} op {Q} API)
1. `sync/schedule_contract.rs` (readiness predicate + permit)
1. `sync/scheduler_notify_await.rs` (concrete scheduler proof)
1. `sync/refines_spec.rs` (bridge to existing theorem stack)
1. `sync/harness.rs` (usage examples and safety checks)
1. `sync/runtime_adapters.rs` (trusted boundary details)

## Verification Command

From repository root:

```bash
verus --crate-type lib mod.rs
```
