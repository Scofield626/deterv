# Hoare-Triple Refactoring Plan for `sync/`

## Motivation

The `sync/` directory verifies VDC (Versioned Dependency Controller) usage for
deterministic execution using VerusSync. The current code has a 900-line monolith
(`vdc_exec.rs`) with 7+ synonymous execution entry points, vacuous linearization,
unspecified runtime adapters, and no clear Hoare-triple presentation.

This refactoring restructures `sync/` into a clean research artifact with explicit
pre/postconditions, inspired by the PoWER paper's version-precondition approach to
verified crash consistency.

## Design Principles

1. **Three canonical operations** with explicit `{P} op {Q}` contracts.
1. **No vacuous linearization** -- clean proof path and clean exec path with an
   explicit trusted boundary at the runtime adapters.
1. **`ordering_preserved` as a first-class invariant** in every API contract.
1. **Runtime adapters carry specifications** so the trusted gap is documented.

## Target File Structure

```
sync/
  vdc_sm.rs                  -- state machine (unchanged)
  runtime_adapters.rs        -- adapters WITH ensures clauses
  vdc_core.rs                -- struct, constructors, private transition wrappers
  hoare_api.rs               -- 3 canonical Hoare-triple operations
  schedule_contract.rs       -- readiness predicate + ExecutionPermit
  scheduler_notify_await.rs  -- unchanged
  refines_spec.rs            -- refinement bridge (updated imports)
  harness.rs                 -- exercises canonical API
```

## The Three Canonical Hoare Triples

### 1. `register_objects`

```text
{ token_coherent(self)
  /\ obj_versions.len() > 0
  /\ max_seq_num(obj_versions) < u64::MAX }

  (prior_keys, next_keys) := register_objects(task_id, obj_versions, ignore_prior, ignore_next)

{ token_coherent(self)
  /\ get_prior_deps_post(old_map, new_map, obj_versions, initial_version,
                          ignore_prior, ignore_next, prior_keys, next_keys) }
```

Registers all object versions in the next-writer map. Returns prior dependency
keys and next signaling keys.

### 2. `schedule`

```text
{ token_coherent(self)
  /\ !task_predecessors.contains_key(task_id)
  /\ forall k in deps: notify_state[k] = Signaled
  /\ forall k in next_keys: notify_state.contains_key(k) }

  schedule(task_id, deps, next_keys, body)

{ token_coherent(self)
  /\ task_id in completed_tasks
  /\ forall k in next_keys: notify_state[k] = Signaled }
```

Full lifecycle: register deps, execute body, complete and signal. The
executable entry point for runtime call sites.

### 3. `schedule_when_ready` (proof-only)

```text
{ token_coherent(self)
  /\ ready_to_execute(task_id)
  /\ forall k in next_keys: notify_state.contains_key(k) }

  schedule_when_ready(task_id, next_keys)

{ token_coherent(self)
  /\ task_id in completed_tasks
  /\ forall k in next_keys: notify_state[k] = Signaled }
```

For proof contexts where readiness has been established by a scheduler-specific
lemma (e.g., notify/await).

## Key Changes

- **Removed**: `LinPred`, `atomic_with_ghost!`, all `_linearized` synonym methods,
  `NoopScheduleExecBody`, vacuous `AtomicU64` usage.
- **Added**: `ensures` on runtime adapter methods, explicit `{P} op {Q}` doc blocks.
- **Split**: `vdc_exec.rs` -> `vdc_core.rs` (internals) + `hoare_api.rs` (public API).
- **Visibility**: `VerifiedVdcExec` fields are `pub(crate)`, not `pub`.
