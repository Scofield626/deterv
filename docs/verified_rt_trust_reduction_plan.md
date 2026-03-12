# verified_rt Trust Reduction and Simplification Plan

## Purpose

This document records the current trust-reduction strategy for `verified_rt/`.

Within the repository naming:

- `verified_rt/` is the verified implementation
- `unverified_rt/` is the unverified implementation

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

`unverified_rt/` is intentionally outside this document's implementation claim. The
Tokio path remains useful, but it should be treated as an unverified
implementation rather than as part of the machine-checked `verified_rt/` story.

## Status Snapshot (2026-03-10)

Verification status from the current tree:

- `verus --crate-type lib mod.rs`: `82 verified, 0 errors`
- `cargo test --no-run`: passed

Current trusted footprint in `verified_rt/`:

- `10` `external_body`
- `2` `external`
- `3` `assume_specification`

Breakdown:

| File | Trusted surface |
|------|-----------------|
| `verified_rt/pool.rs` | 2 `external_body`, 2 `external`, 3 `assume_specification` |
| `verified_rt/vdc/vdc_exec.rs` | 7 `external_body` |
| `verified_rt/task.rs` | 1 `external_body` |
| `verified_rt/signal.rs` | 0 trusted wrappers; blocking substrate lives in `external_body` methods |

## What Was Completed

### 1. Public API reduction

Removed:

- `spawn_task_verified_with_registration`
- `SpawnedTask<T>`

Result:

- `spawn_task_verified` is the main joinable public task entrypoint
- `spawn_task_verified_detached` is the fire-and-forget fast path
- proof-carrying worker witnesses no longer leak into the public runtime API

### 2. Signal subsystem reduction

Removed:

- `verified_rt/signal_fact_sm.rs`
- `verified_rt/signal_protocol.rs`
- proof-carrying wait/notify exec wrappers in `verified_rt/signal.rs`
- ghost payload in `VerifiedNotify` used only for proof transport

Result:

- `verified_rt/signal.rs` is now just the real one-shot primitive plus the actual
  worker loops
- `verified_rt/signal_facts.rs` contains the full committed-fact proof story

### 3. Dead proof substrate removal

Removed:

- `verified_rt/committed.rs`

Reason:

- the active lifecycle no longer needs a separate committed-token substrate
- the persistent committed-fact context is sufficient for the wait proof

### 4. Registration-path collapse

Removed from `verified_rt/vdc.rs`:

- `register_task_model_from_registered_view`
- `register_task_model_from_registered_view_with_witnesses`
- `register_task_model_from_vdc_state`
- `register_task_model_from_vdc_state_with_witnesses`
- `remove_prior_with_state`

Result:

- one canonical verified-runtime registration proof path remains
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

### 6. Ghost registration verification

Completed outside `verified_rt/`, but directly relevant to the project TCB:

- `sync/pessimistic/dep_controller.rs:init_controller`
- `sync/pessimistic/dep_controller.rs:register_task`

These were semantically loaded trusted ghost adapters. They are now verified,
so the main remaining trust for the verified implementation is standard-library
substrate rather than dependency semantics.

### 7. Witness-stack reduction

Removed from `verified_rt/vdc.rs` and `verified_rt/lifecycle.rs`:

- `VerifiedRtRegistration`
- `VerifiedRtSignalWitnessBatch`
- `register_task_model`
- the dead slot/batch proof helpers tied to the old proof-carrying exec path
- the unused non-stateful `next_task_id`

Result:

- `register_task_model_with_witnesses` is now the one canonical internal
  registration result
- the lifecycle consumes signal obligations directly instead of routing them
  through a second proof-side batch wrapper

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
| `verified_rt/pool.rs` | native threads and channels are outside Verus |
| `verified_rt/vdc/vdc_exec.rs` exec shell | lock/map mutation over `RwLock<HashMap<...>>` |
| `verified_rt/task.rs:invoke_task_body` | user closure is opaque |
| `std::hint::spin_loop` spec | wait hint for the spin loop |

### No longer trusted

- a global wait-to-resolved bridge
- a proof-carrying public spawn path
- a separate committed-token proof substrate outside the active lifecycle path

## Remaining Complexity

### The VDC code is split, but the proof story is still dense

The VDC module is no longer one 900-line file. It is now split into:

- `verified_rt/vdc/vdc_exec.rs`
- `verified_rt/vdc/vdc_model.rs`
- `verified_rt/vdc/vdc_linking.rs`

That isolates the trusted exec shell from the proof-side model, which was the
main structural simplification target. The remaining complexity is now mostly
inside the proof-side witness story rather than in file layout.

### Internal witness granularity is still higher than ideal

The following internal proof objects remain:

- `VerifiedRtRegistrationWitness`

This witness is no longer part of the public story, which is already a major
improvement. It still creates some local proof complexity, but less than the
previous stacked registration-plus-batch structure.

## Recommended Next Steps

### 1. Keep the scoped `#![deny(unsafe_code)]` boundary intact

`framework/`, `sync/`, and the proof-heavy `verified_rt` modules now deny
unsafe code explicitly. The substrate adapters remain outside that lint
boundary because Verus `assume_specification` is linted as unsafe even when the
underlying code is the intended trusted wrapper.

### 2. Keep task-input normalization at one boundary

This is now done through `TaskSpec::try_new(...)` at the `verified_rt`
boundary. The runtime no longer pushes `unique_obj_ids` and related shape
assumptions directly onto every spawn caller.

The remaining design constraint is to keep new APIs using that normalized
boundary instead of reintroducing raw `Vec<(ObjId, SeqNum)>` proof obligations.

## Verification Gate for Future Changes

Any further simplification should preserve these properties:

1. Public spawn APIs should stay on the normalized `TaskSpec` boundary and
   should not reintroduce raw `Vec<(ObjId, SeqNum)>` proof obligations.
1. Non-initial wait justification continues to come from `SignalFactCtx`, not
   from an upfront "already resolved" assumption.
1. The concrete worker path being justified remains:
   register -> wait -> cleanup -> body -> signal.
1. New helpers should not recreate multiple equivalent registration proof paths.

## Notes on Testing

`tests/verified_rt_integration.rs` uses mirror exec types because Cargo tests do
not directly link the Verus-verified `verified_rt` artifact. Those tests still
matter: they validate the same synchronization pattern over the same concrete
primitives:

- one-shot spin-wait signals
- `RwLock<HashMap>` slot table
- fixed-size thread pool with `mpsc`

So the expected workflow remains:

1. verify with Verus
1. build or run the mirror Cargo tests for the exec pattern
