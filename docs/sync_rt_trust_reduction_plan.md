# sync_rt Trust Reduction and Simplification Plan

## Purpose

This document records the current trust-reduction strategy for `sync_rt/`.

The goal is not to verify `std::thread`, channels, atomics, or `RwLock`
internals. The goal is to ensure that:

- protocol semantics are verified
- runtime refinement is verified
- the remaining trust is concentrated in small substrate wrappers

This plan used to be written as a forward-looking phase log. After the March
10, 2026 simplification, most of the important structural changes are already
landed, so this document now serves as:

- a current status snapshot
- a record of what was simplified
- a guide for the next meaningful cleanup steps

## Status Snapshot (2026-03-10)

Verification status from the current tree:

- `verus --crate-type lib mod.rs`: `87 verified, 0 errors`
- `cargo test --no-run`: passed

Current trusted footprint in `sync_rt/`:

- `10` `external_body`
- `2` `external`
- `3` `assume_specification`

Breakdown:

| File | Trusted surface |
|------|-----------------|
| `sync_rt/pool.rs` | 2 `external_body`, 2 `external`, 2 `assume_specification` |
| `sync_rt/vdc.rs` | 7 `external_body` |
| `sync_rt/task.rs` | 1 `external_body` |
| `sync_rt/signal.rs` | 1 `assume_specification` |

## What Was Completed

### 1. Public API reduction

Removed:

- `spawn_task_sync_with_registration`
- `SpawnedTask<T>`

Result:

- `spawn_task_sync` is now the only public task entrypoint
- proof-carrying worker witnesses no longer leak into the public runtime API

### 2. Signal subsystem reduction

Removed:

- `sync_rt/signal_fact_sm.rs`
- `sync_rt/signal_protocol.rs`
- proof-carrying wait/notify exec wrappers in `sync_rt/signal.rs`
- ghost payload in `SyncNotify` used only for proof transport

Result:

- `sync_rt/signal.rs` is now just the real one-shot primitive plus the actual
  worker loops
- `sync_rt/signal_facts.rs` contains the full committed-fact proof story

### 3. Dead proof substrate removal

Removed:

- `sync_rt/committed.rs`

Reason:

- the active lifecycle no longer needs a separate committed-token substrate
- the persistent committed-fact context is sufficient for the wait proof

### 4. Registration-path collapse

Removed from `sync_rt/vdc.rs`:

- `register_task_model_from_registered_view`
- `register_task_model_from_registered_view_with_witnesses`
- `register_task_model_from_vdc_state`
- `register_task_model_from_vdc_state_with_witnesses`
- `remove_prior_with_state`

Result:

- one canonical sync-rt registration proof path remains
- the code no longer re-encodes the same registration semantics from multiple
  starting points

### 5. Wait proof correction

The lifecycle used to drift toward an invalid story where dependent versions
were assumed resolved before the worker waited. That was fixed.

Current rule:

- initial dependencies are justified from `dep_state.head`
- non-initial dependencies are justified from predecessor committed facts in
  `SignalFactCtx`

This preserves the real runtime behavior where a successor can start before its
predecessor finishes and must block on the predecessor signal.

## Current Design Principles

### Trust primitives, not protocol steps

Trusted:

- thread pool internals
- channel internals
- `RwLock<HashMap<...>>` internals
- opaque user callback invocation

Verified:

- registration semantics
- dependency resolution
- task-id threading through the tracked controller state
- commit-before-signal ordering via simulation

### Keep the protocol single-sourced

The runtime should refine the already-verified pessimistic lifecycle. It should
not maintain a second semantically independent explanation of:

- register
- wait
- execute
- signal

### Keep proof-only machinery internal

Witness objects are still necessary, but they should remain internal to the
runtime refinement layer. Public API complexity is not proof quality.

## Current Trust Boundary

### Still trusted

| Area | Why |
|------|-----|
| `sync_rt/pool.rs` | native threads and channels are outside Verus |
| `sync_rt/vdc.rs` exec shell | lock/map mutation over `RwLock<HashMap<...>>` |
| `sync_rt/task.rs:invoke_task_body` | user closure is opaque |
| `std::hint::spin_loop` spec | wait hint for the spin loop |

### No longer trusted

- a global wait-to-resolved bridge
- a proof-carrying public spawn path
- a separate committed-token proof substrate outside the active lifecycle path

## Remaining Complexity

### `sync_rt/vdc.rs` is still the main complexity sink

It mixes:

- trusted exec slot-table operations
- sync-rt registration modeling
- witness construction
- linking lemmas

This is the most valuable next simplification target.

### Internal witness granularity is still higher than ideal

The following internal proof objects remain:

- `SyncRtRegistrationWitness`
- `SyncRtWaitWitnessBatch`
- `SyncRtSignalWitnessBatch`

They are no longer part of the public story, which is already a major
improvement. But they still create local complexity inside `vdc.rs` and
`lifecycle.rs`.

## Recommended Next Steps

### 1. Split `sync_rt/vdc.rs` by role

Recommended split:

- `vdc_exec.rs`
- `vdc_model.rs`
- `vdc_linking.rs`

This would reduce context load and make the trust boundary easier to inspect.

### 2. Consider one canonical internal registration result

If the verifier tolerates it, the witness structures could be collapsed into a
single internal registration object rather than separate registration / wait /
signal batch layers.

This should be done carefully. The current layering may still be helping solver
performance.

### 3. Normalize task inputs earlier

The runtime currently relies on callers satisfying `unique_obj_ids`.
Introducing a normalized internal `TaskSpec`-style object at the `sync_rt`
boundary could make the registration narrative simpler, as long as it does not
reintroduce duplicated proof encodings.

## Verification Gate for Future Changes

Any further simplification should preserve these properties:

1. `spawn_task_sync` remains the only public spawn API.
1. Non-initial wait justification continues to come from `SignalFactCtx`, not
   from an upfront "already resolved" assumption.
1. The concrete worker path being justified remains:
   register -> wait -> cleanup -> body -> signal.
1. New helpers should not recreate multiple equivalent registration proof paths.

## Notes on Testing

`tests/sync_rt_integration.rs` uses mirror exec types because Cargo tests do
not directly link the Verus-verified `sync_rt` artifact. Those tests still
matter: they validate the same synchronization pattern over the same concrete
primitives:

- one-shot spin-wait signals
- `RwLock<HashMap>` slot table
- fixed-size thread pool with `mpsc`

So the expected workflow remains:

1. verify with Verus
1. build or run the mirror Cargo tests for the exec pattern
