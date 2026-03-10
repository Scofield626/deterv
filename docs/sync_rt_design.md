# sync_rt Design Specification

Deterministic concurrent execution runtime verified in Verus.

## 1. Purpose

`sync_rt` is the synchronous replacement for the async `runtime/` crate. It
uses OS threads, a fixed-size thread pool, and one-shot spin-wait signals
instead of tokio tasks and `tokio::sync::Notify`, which are opaque to the
Verus verifier.

Tasks still run concurrently. "sync" refers to avoiding `async/await`, not to
sequential execution.

The point of `sync_rt` is not to prove `std::thread`, channels, or `RwLock`.
The point is to make the runtime shape visible enough that Verus can check the
structural correspondence between:

- the concrete exec lifecycle:
  register -> wait -> cleanup -> execute -> signal
- the ghost lifecycle:
  `register_task` -> `all_deps_resolved` -> `commit_and_prove` -> successor wakeup

## 2. Architecture Overview

```
┌──────────────────────────────────────────────────────────────┐
│                           User Code                          │
│ spawn_task_sync(pool, vdc, obj_versions, task_id, state, f) │
└───────────────────────────────┬──────────────────────────────┘
                                │
┌───────────────────────────────▼──────────────────────────────┐
│                    sync_rt/task.rs (verified)               │
│ register task -> submit worker                              │
│ worker: wait -> cleanup -> body -> signal                   │
└───────┬────────────────┬─────────────────┬──────────────────┘
        │                │                 │
        ▼                ▼                 ▼
   pool.rs           vdc.rs           signal.rs
   trusted           mixed            verified
   thread pool       slot table       one-shot notify

                                ┌─────────────────────────────┐
                                │ proof-only refinement layer │
                                │ lifecycle.rs                │
                                │ signal_facts.rs             │
                                └─────────────────────────────┘
```

### Current module layout

| Module | Role |
|--------|------|
| `sync_rt/task.rs` | only public spawn path and concrete worker orchestration |
| `sync_rt/pool.rs` | trusted thread-pool shell |
| `sync_rt/vdc.rs` | trusted slot-table substrate plus sync-rt registration model |
| `sync_rt/signal.rs` | minimal verified one-shot signal primitive |
| `sync_rt/signal_facts.rs` | persistent committed-fact protocol for waited deps |
| `sync_rt/lifecycle.rs` | end-to-end simulation/refinement proof |

### Public surface

The runtime surface is intentionally small:

| Item | File | Notes |
|------|------|-------|
| `SyncPool`, `PoolHandle<T>` | `sync_rt/pool.rs` | external scheduler substrate |
| `SyncNotify` | `sync_rt/signal.rs` | one-shot wait/notify primitive |
| `SyncVdc`, `SyncVdcState` | `sync_rt/vdc.rs` | slot controller + tracked ghost state |
| `spawn_task_sync` | `sync_rt/task.rs` | only public spawn API |

What is no longer public:

- `SpawnedTask<T>`
- `spawn_task_sync_with_registration`
- any proof-carrying worker exec path

That simplification is deliberate. The proof-only witness structures still
exist, but they are internal runtime-refinement machinery rather than part of
the public API story.

## 3. Verification Methodology and Layering

The top-level project claim in `design.tex` is framework-oriented, not
runtime-oriented. `sync_rt` should be read as one runtime refinement of the
framework and protocol layers, not as the framework itself.

### Layer map

| Layer | Scope | Main files | What belongs here | What should not leak upward |
|-------|-------|------------|-------------------|-----------------------------|
| **L0 Framework contract** | reusable across runtimes | `framework/` | `DepState`, `Permit`, `resolved`, `all_deps_resolved`, `commit_effects` | slots, handles, thread-pool concerns |
| **L1 Protocol / concurrency control** | reusable within pessimistic control | `sync/pessimistic/` | `DepController`, `register_task`, `CommitProof`, controller invariants | runtime slot-table internals |
| **L2 Runtime refinement** | specific to `sync_rt` | `sync_rt/{task,vdc,signal,lifecycle,signal_facts}.rs` | witness meanings, registration correspondence, simulation lemmas | `RwLock`, channel, thread internals |
| **L3 Trusted substrate** | implementation shell | `sync_rt/{pool,vdc,task}.rs` plus `spin_loop` spec | `external_body`, `external`, `assume_specification` wrappers | protocol claims beyond wrapper postconditions |
| **L4 Proof plumbing** | local solver support | mostly private lemmas in `sync_rt/*.rs` | sequence/index/domain bookkeeping | top-level design claims |

### Reading order

1. L0 defines the reusable semantic contract.
1. L1 instantiates one concurrency-control protocol.
1. L2 proves that `sync_rt` refines L1.
1. L3 isolates the irreducible trusted substrate.
1. L4 exists only to make L2 verifiable.

### Design rules

- Keep framework semantics in L0/L1.
- Keep runtime-specific correspondence in L2.
- Keep trusted code small and local in L3.
- Keep solver-driven bookkeeping in L4 and out of the main design narrative.

This is why the current simplification aggressively removed duplicate
registration wrappers and proof-carrying exec entrypoints: they were making L2
look like framework complexity.

### How specs should build up

The intended build-up is a stack:

1. Framework semantics:
   `resolved`, `all_deps_resolved`, `commit_effects`
1. Protocol semantics:
   `register_task`, `controller_inv`, `commit_and_prove`
1. Runtime correspondence:
   sync-rt wait witnesses, signal obligations, signal facts, simulation lemmas
1. Trusted substrate:
   pool, lock/map shell, opaque user callback

If a new helper only converts between multiple equivalent runtime proof
encodings, it is probably accidental complexity and should be treated with
suspicion.

## 4. Core Types

### Framework and protocol types

| Type | File | Description |
|------|------|-------------|
| `ObjId` | `framework/types.rs` | object identifier |
| `SeqNum` | `framework/types.rs` | version number |
| `TaskId` | `framework/types.rs` | task identifier |
| `INITIAL_VERSION` | `framework/types.rs` | starting version for all objects |
| `DepState` | `framework/ghost_state.rs` | ghost head map + completed task set |
| `Permit` | `framework/ghost_state.rs` | deps + writes for one task |
| `CommitProof` | `sync/pessimistic/protocol.rs` | proof that commit occurred |
| `DepController` | `sync/pessimistic/dep_controller.rs` | ghost registration controller |

### Runtime types

| Type | File | Verified? | Description |
|------|------|-----------|-------------|
| `SyncPool` | `sync_rt/pool.rs` | trusted | fixed-size worker pool |
| `PoolHandle<T>` | `sync_rt/pool.rs` | trusted | join handle for submitted work |
| `SyncNotify` | `sync_rt/signal.rs` | verified | one-shot atomic signal |
| `SyncVdc` | `sync_rt/vdc.rs` | mixed | versioned dependency controller |
| `SyncVdcState` | `sync_rt/vdc.rs` | verified | tracked registered-view / task-id state |

### Proof-only runtime witness types

| Type | File | Role |
|------|------|------|
| `SyncRtRegistration` | `sync_rt/vdc.rs` | permit + controller pair for sync-rt registration |
| `WaitWitness` | `sync_rt/vdc.rs` | meaning of one predecessor slot |
| `SignalObligation` | `sync_rt/vdc.rs` | meaning of one successor slot |
| `SyncRtRegistrationWitness` | `sync_rt/vdc.rs` | registration + local wait/signal meanings |
| `SyncRtWaitWitnessBatch` | `sync_rt/vdc.rs` | worker-facing copy of wait meanings |
| `SyncRtSignalWitnessBatch` | `sync_rt/vdc.rs` | proof-side copy of signal meanings |
| `SignalFactCtx` | `sync_rt/signal_facts.rs` | persistent committed-fact context aligned with `DepState.head` |

These witness types are still present because the lifecycle proof needs them,
but they are intentionally internal. They no longer define the public runtime
API.

## 5. Concrete Task Lifecycle

Every task follows the same concrete worker shape:

1. register
1. wait
1. cleanup
1. execute body
1. signal successors

The proof obligation is to show that this shape refines the already-verified
ghost lifecycle.

### Phase 1: Input discipline

`spawn_task_sync` requires:

```rust
unique_obj_ids(obj_versions@)
```

The runtime no longer deduplicates object IDs internally. Callers provide a
normalized list up front, and the proof model uses:

- `obj_versions_write_set`
- `first_occurrence_map`

to connect that list to the ghost controller state.

### Phase 2: Registration

Concrete registration happens via:

```rust
vdc.register_task_bundle_with_state(task_id, &obj_versions, Tracked(state))
```

which returns:

- `prior_slots`
- `next_slots`
- `prior_handles`
- `next_handles`

Concrete meaning:

- if `(obj, seq)` is above `INITIAL_VERSION`, the worker must wait on slot
  `(obj, seq)`
- the worker always signals slot `(obj, seq + 1)` after completion

Ghost meaning:

- `register_task_model`
- `register_task_model_with_witnesses`

These are the canonical sync-rt proof entrypoints. The older
`register_task_model_from_*` families were removed because they duplicated the
same semantics from multiple starting points.

### Phase 3: Wait for predecessors

Concrete worker behavior:

```rust
wait_on_prior_handles_untyped(&prior_handles)
```

Each handle blocks until its predecessor signals the corresponding slot.

Ghost justification is split in two:

- initial-version dependencies come directly from `dep_state.head`
- non-initial dependencies come from committed predecessor facts tracked in
  `SignalFactCtx`

This is important. The lifecycle does **not** assume that successor
dependencies are already resolved before the wait begins. That would be too
strong and would fail to model the normal case where T2 is submitted while T1
is still running.

Instead, the proof uses:

- `initial_obj_versions_resolved`
- `obj_versions_at_or_above_initial`
- `signal_fact_ctx_covers_non_initial_obj_versions`
- `lemma_signal_fact_ctx_resolves_wait_batch`
- `lemma_sync_rt_signal_fact_ctx_resolve_permit`

to justify the real register -> wait -> commit -> signal path.

### Phase 4: Cleanup and execute

Concrete worker behavior:

```rust
vdc.remove_prior(&obj_versions);
let value = invoke_task_body(body);
```

`remove_prior` is an exec optimization: once a wait slot has been consumed, it
can be deleted from the slot table. It has no direct ghost counterpart.

`invoke_task_body` remains `external_body` because user code is intentionally
opaque to the runtime proof.

### Phase 5: Signal successors

Concrete worker behavior:

```rust
notify_successors_untyped(&next_handles)
```

Each successor slot is notified after the body returns.

The proof does not push `DepState` or `CommitProof` through the pool boundary.
Instead, `sync_rt/lifecycle.rs` proves a simulation lemma showing that the
concrete worker ordering refines the already-verified pessimistic lifecycle,
which does produce the corresponding `CommitProof`.

## 6. Module Details

### `pool.rs`

Purpose:

- amortize thread creation
- provide `submit` / `join` shell for the worker closure

Trust model:

- `SyncPool` and `PoolHandle<T>` are trusted substrate wrappers
- the semantics are surfaced to Verus through `assume_specification`

### `signal.rs`

Purpose:

- minimal one-shot synchronization primitive used by the concrete runtime

Current design:

- one atomic ready bit
- slot identity carried in the atomic constant
- `new`, `notify_one`, `wait`
- `wait_on_prior_handles_untyped`
- `notify_successors_untyped`

What was removed:

- ghost payload inside `SyncNotify` used only for proof transport
- proof-carrying wait/notify exec wrappers

That proof transport now lives entirely in `signal_facts.rs`, which is a better
separation of concerns.

### `signal_facts.rs`

Purpose:

- maintain the proof-side committed-fact story for waited dependencies

Current contents:

- `SignalFactSM`
- `SignalFactCtx`
- `signal_fact_init`
- `signal_fact_advance_head`
- `signal_fact_record_committed`
- `lemma_committed_token_resolves`
- `lemma_signal_fact_ctx_resolves_wait_batch`

This module is the merged replacement for the old split between
`signal_fact_sm.rs` and `signal_protocol.rs`.

### `vdc.rs`

Purpose:

- concrete slot table for `(ObjId, SeqNum) -> Arc<SyncNotify>`
- sync-rt registration model and witness construction

Public exec-facing surface:

- `SyncVdc::new`
- `SyncVdc::init_state`
- `SyncVdc::next_task_id_with_state`

Internal exec-facing helpers:

- `register_task_bundle_with_state`
- `remove_prior`

Proof-side contents:

- `unique_obj_ids`
- `obj_versions_write_set`
- `first_occurrence_map`
- `register_task_model`
- `register_task_model_with_witnesses`
- wait/signal witness batch lemmas

This file is still the main complexity sink because it mixes trusted exec
logic, proof modeling, and linking lemmas in one place.

### `task.rs`

Purpose:

- verified runtime orchestration around the trusted pool and VDC substrate

Current shape:

- internal `run_registered_task`
- public `spawn_task_sync`

There is only one spawn path now. The previous proof-carrying spawn overload
was removed because it duplicated the same worker story in a more elaborate
surface API.

### `lifecycle.rs`

Purpose:

- prove the end-to-end sync-rt worker simulation
- provide a small concrete harness (`harness_sync_rt_two_task_chain`)

Current proof story:

- registration uses `register_task_model_with_witnesses`
- wait justification uses `SignalFactCtx`
- commit uses `commit_and_prove`
- signal obligations are matched against the resulting `CommitProof`

## 7. Trust Boundary and Verification Status

### Current trusted footprint

Current counts in `sync_rt/`:

- `10` `external_body`
- `2` `external`
- `3` `assume_specification`

Breakdown:

| Area | Trusted pieces |
|------|----------------|
| `sync_rt/pool.rs` | 2 `external_body`, 2 `external`, 2 `assume_specification` |
| `sync_rt/vdc.rs` | 7 `external_body` |
| `sync_rt/task.rs` | 1 `external_body` (`invoke_task_body`) |
| `sync_rt/signal.rs` | 1 `assume_specification` (`spin_loop`) |

### What is trusted

- pool/channel/thread internals
- lock/map internals of `SyncVdc`
- opaque user callback invocation
- spin-loop hint specification

### What is verified

- `spawn_task_sync`
- concrete worker ordering
- sync-rt registration model
- wait witness meanings
- signal obligation meanings
- signal-fact protocol
- end-to-end lifecycle simulation lemma

### What is no longer trusted

- a global wait-to-resolved bridge
- a public proof-carrying spawn surface
- a separate committed-token proof substrate outside the active lifecycle path

## 8. Usage

### Verified-style usage

The normal sync-rt spawn flow is:

```rust
let pool = SyncPool::new(4);
let vdc = Arc::new(SyncVdc::new());
let tracked mut state = vdc.init_state();

let obj = ObjId { id: 1 };
let v0 = SeqNum { value: INITIAL_VERSION };
let id1 = vdc.next_task_id_with_state(Tracked(&mut state));

let h1 = spawn_task_sync(
    &pool,
    vdc.clone(),
    vec![(obj, v0)],
    id1,
    Tracked(&mut state),
    || { 42 },
);

let v1 = v0.next_exec();
let id2 = vdc.next_task_id_with_state(Tracked(&mut state));

let h2 = spawn_task_sync(
    &pool,
    vdc.clone(),
    vec![(obj, v1)],
    id2,
    Tracked(&mut state),
    || { 99 },
);

let _ = h1.join();
let _ = h2.join();
```

The important usage rule is that callers thread the tracked `SyncVdcState`
token through every spawn. There is no weaker stateless overload anymore.

### Cargo-test usage

Cargo tests cannot directly link the Verus-verified `sync_rt` artifact, so
`tests/sync_rt_integration.rs` uses mirror exec types over the same primitives:

- `AtomicBool` spin-wait
- `RwLock<HashMap>`
- thread pool + `mpsc`

That test file validates the runtime pattern with linear chains, diamonds, and
independent tasks.

## 9. March 10, 2026 Simplification

The recent simplification removed a large amount of historical proof structure:

- `sync_rt/committed.rs`
- `sync_rt/signal_fact_sm.rs`
- `sync_rt/signal_protocol.rs`
- `SpawnedTask<T>`
- `spawn_task_sync_with_registration`
- the witness-carrying worker exec path
- dead proof-carrying wait/notify exec loops
- redundant `register_task_model_from_*` wrapper families

The simplification goal was not "make the docs shorter." It was:

- one public spawn API
- one concrete worker path
- one signal-fact protocol
- one canonical registration proof path

The design doc should therefore stay rich about architecture and methodology,
while staying narrow about which code paths are still real.

## 10. What Still Needs Work

The main remaining simplification target is `sync_rt/vdc.rs`.

It still mixes:

- trusted exec slot-table operations
- sync-rt registration modeling
- witness construction
- linking lemmas

The next high-value cleanup would be to split it by role, for example into:

- `vdc_exec.rs`
- `vdc_model.rs`
- `vdc_linking.rs`

That would reduce context load without changing the proof story.
