# verified_rt Design Specification

Deterministic concurrent execution runtime verified in Verus.

Within this repository:

- `verified_rt/` is the verified implementation
- `unverified_rt/` is the unverified implementation

## 1. Purpose

`verified_rt` is the verified implementation of the deterministic-execution
runtime. It uses OS threads, a fixed-size thread pool, and one-shot blocking
signals (`Mutex<bool>` + `Condvar`) instead of tokio tasks and
`tokio::sync::Notify`, which are opaque to the Verus verifier.

`unverified_rt/` still exists as an unverified implementation. It is useful as an
engineering path and correspondence reference, but it is outside the
machine-checked implementation claim.

Tasks still run concurrently. "sync" refers to avoiding `async/await`, not to
sequential execution.

The point of `verified_rt` is not to prove `std::thread`, channels, or `RwLock`.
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
│ spawn_task_verified(pool, vdc, task_spec, task_id, state, f)│
└───────────────────────────────┬──────────────────────────────┘
                                │
┌───────────────────────────────▼──────────────────────────────┐
│                  verified_rt/task.rs (verified)             │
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
| `verified_rt/task.rs` | only public spawn path and concrete worker orchestration |
| `verified_rt/pool.rs` | trusted thread-pool shell |
| `verified_rt/vdc.rs` + `verified_rt/vdc/*.rs` | module root plus split VDC exec/model/linking code |
| `verified_rt/signal.rs` | trusted one-shot blocking signal (`Mutex` + `Condvar`) |
| `verified_rt/signal_facts.rs` | persistent committed-fact protocol for waited deps |
| `verified_rt/lifecycle.rs` | end-to-end simulation/refinement proof |

### Public surface

The runtime surface is intentionally small:

| Item | File | Notes |
|------|------|-------|
| `VerifiedPool`, `PoolHandle<T>` | `verified_rt/pool.rs` | external scheduler substrate |
| `VerifiedNotify` | `verified_rt/signal.rs` | one-shot wait/notify primitive |
| `VerifiedVdc`, `VerifiedVdcState`, `TaskSpec` | `verified_rt/vdc.rs` | slot controller, tracked ghost state, normalized task input |
| `spawn_task_verified` | `verified_rt/task.rs` | only public spawn API |

What is no longer public:

- `SpawnedTask<T>`
- `spawn_task_verified_with_registration`
- any proof-carrying worker exec path

That simplification is deliberate. The proof-only witness structures still
exist, but they are internal runtime-refinement machinery rather than part of
the public API story.

## 3. Verification Methodology and Layering

The top-level project claim in `design.tex` is framework-oriented, not
runtime-oriented. `verified_rt` should be read as the verified implementation of
that framework and protocol stack, not as the framework itself. `unverified_rt/` is
the unverified implementation that follows the same protocol shape without a
machine-checked runtime refinement proof.

### Layer map

| Layer | Scope | Main files | What belongs here | What should not leak upward |
|-------|-------|------------|-------------------|-----------------------------|
| **L0 Framework contract** | reusable across runtimes | `framework/` | `DepState`, `Permit`, `resolved`, `all_deps_resolved`, `commit_effects` | slots, handles, thread-pool concerns |
| **L1 Protocol / concurrency control** | reusable within pessimistic control | `sync/pessimistic/` | `DepController`, `register_task`, `CommitProof`, controller invariants | runtime slot-table internals |
| **L2 Runtime refinement** | specific to `verified_rt` | `verified_rt/{task,lifecycle,signal_facts}.rs` plus `verified_rt/vdc/{vdc_model,vdc_linking}.rs` | witness meanings, registration correspondence, simulation lemmas | `RwLock`, channel, thread internals |
| **L3 Trusted substrate** | implementation shell | `verified_rt/{pool,task,signal}.rs`, `verified_rt/vdc/vdc_exec.rs` | `external_body`, `external`, `assume_specification` wrappers | protocol claims beyond wrapper postconditions |
| **L4 Proof plumbing** | local solver support | mostly private lemmas in `verified_rt/*.rs` | sequence/index/domain bookkeeping | top-level design claims |

### Reading order

1. L0 defines the reusable semantic contract.
1. L1 instantiates one concurrency-control protocol.
1. L2 proves that `verified_rt` refines L1.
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
   verified-runtime wait witnesses, signal obligations, signal facts, simulation lemmas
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
| `VerifiedPool` | `verified_rt/pool.rs` | trusted | fixed-size worker pool |
| `PoolHandle<T>` | `verified_rt/pool.rs` | trusted | join handle for submitted work |
| `VerifiedNotify` | `verified_rt/signal.rs` | trusted | one-shot blocking signal (`Mutex` + `Condvar`) |
| `VerifiedVdc` | `verified_rt/vdc/vdc_exec.rs` | mixed | versioned dependency controller |
| `VerifiedVdcState` | `verified_rt/vdc/vdc_exec.rs` | verified | tracked registered-view / task-id state |

### Internal proof-only witness types

| Type | File | Role |
|------|------|------|
| `WaitWitness` | `verified_rt/vdc/vdc_linking.rs` | meaning of one predecessor slot |
| `SignalObligation` | `verified_rt/vdc/vdc_linking.rs` | meaning of one successor slot |
| `VerifiedRtRegistrationWitness` | `verified_rt/vdc/vdc_linking.rs` | canonical registration result: permit, controller, and local wait/signal meanings |
| `SignalFactCtx` | `verified_rt/signal_facts.rs` | persistent committed-fact context aligned with `DepState.head` |

These witness types are still present because the lifecycle proof needs them,
but they are intentionally internal to `verified_rt`. They are not part of the
supported runtime API surface.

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

`spawn_task_verified` requires a normalized `TaskSpec`:

```rust
let task_spec = TaskSpec::try_new(obj_versions).unwrap();
```

The normalization boundary checks:

- one entry per object (`unique_obj_ids`)
- no `u64::MAX` sequence numbers

The runtime no longer deduplicates object IDs internally. Callers normalize
once up front, and the proof model uses:

- `obj_versions_write_set`
- `first_occurrence_map`

to connect `task_spec.view()` to the ghost controller state. This keeps
`unique_obj_ids` and related shape constraints inside the constructor path
instead of forcing them onto every spawn caller.

### Phase 2: Registration

Concrete registration happens via:

```rust
vdc.register_task_bundle_with_state(task_id, &task_spec, Tracked(state))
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

- `register_task_model_with_witnesses`

This is the canonical verified-runtime proof entrypoint. The older
`register_task_model_from_*` families and the extra `register_task_model`
wrapper were removed because they duplicated the same semantics from multiple
starting points.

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
- `lemma_verified_rt_signal_fact_ctx_resolve_permit`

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
Instead, `verified_rt/lifecycle.rs` proves a simulation lemma showing that the
concrete worker ordering refines the already-verified pessimistic lifecycle,
which does produce the corresponding `CommitProof`.

## 6. Module Details

### `pool.rs`

Purpose:

- amortize thread creation
- provide `submit` / `join` shell for the worker closure

Trust model:

- `VerifiedPool` and `PoolHandle<T>` are trusted substrate wrappers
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

- ghost payload inside `VerifiedNotify` used only for proof transport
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

### `vdc.rs` and `vdc/`

Purpose:

- concrete slot table for `(ObjId, SeqNum) -> Arc<VerifiedNotify>`
- verified-runtime registration model and witness construction

Current structure:

- `verified_rt/vdc.rs`: module root and public re-exports
- `verified_rt/vdc/vdc_exec.rs`: trusted exec shell and tracked `VerifiedVdcState`
- `verified_rt/vdc/vdc_model.rs`: slot/list modeling and indexing lemmas
- `verified_rt/vdc/vdc_linking.rs`: witness types and registration-to-permit linkage

Public exec-facing surface:

- `VerifiedVdc::new`
- `VerifiedVdc::init_state`
- `VerifiedVdc::next_task_id_with_state`

Internal exec-facing helpers:

- `register_task_bundle_with_state`
- `remove_prior`

Internal proof-side contents:

- `task_spec_well_formed`
- `unique_obj_ids`
- `obj_versions_write_set`
- `first_occurrence_map`
- `register_task_model_with_witnesses`
- wait-witness extraction and registration-to-permit linking helpers

The important simplification is that these roles are now physically split, so
the trusted `RwLock<HashMap<...>>` shell is isolated in `vdc_exec.rs` instead
of being interleaved with the proof-side model.

### `task.rs`

Purpose:

- verified runtime orchestration around the trusted pool and VDC substrate

Current shape:

- internal `run_registered_task`
- public `spawn_task_verified`

There is only one spawn path now. The previous proof-carrying spawn overload
was removed because it duplicated the same worker story in a more elaborate
surface API.

### `lifecycle.rs`

Purpose:

- prove the end-to-end verified-runtime worker simulation
- keep a small internal proof harness (`harness_verified_rt_two_task_chain`)

Current proof story:

- registration uses `register_task_model_with_witnesses`
- wait justification uses `SignalFactCtx`
- commit uses `commit_and_prove`
- signal obligations are matched against the resulting `CommitProof`

## 7. Trust Boundary and Verification Status

### Current trusted footprint

Current counts in `verified_rt/`:

- `14` `external_body`
- `2` `external`
- `2` `assume_specification`

Breakdown:

| Area | Trusted pieces |
|------|----------------|
| `verified_rt/pool.rs` | 2 `external_body`, 2 `external`, 2 `assume_specification` |
| `verified_rt/vdc/vdc_exec.rs` | 6 `external_body` |
| `verified_rt/task.rs` | 1 `external_body` (`invoke_task_body`) |
| `verified_rt/signal.rs` | 4 `external_body` (struct + `new` + `notify_one` + `wait`) |

### What is trusted

- pool work queue (`crossbeam-channel` MPMC) and thread internals
- `VerifiedVdc` slot map (`dashmap::DashMap`, sharded concurrent map)
- opaque user callback invocation
- `VerifiedNotify` blocking signal (`std::sync::Mutex` + `Condvar`)

### Trusted external crates

- `dashmap` 6 — sharded concurrent hash map for VDC slot table
- `crossbeam-channel` 0.5 — MPMC channel for pool work queue

Verus verification requires these crates compiled with the Verus-compatible
toolchain (rustc 1.91.0). Use `scripts/verus-check.sh` to run verification
with the correct `--extern` flags.

### What is verified

- `spawn_task_verified`
- concrete worker ordering
- verified-runtime registration model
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

The normal verified-runtime spawn flow is:

```rust
let pool = VerifiedPool::new(4);
let vdc = Arc::new(VerifiedVdc::new());
let tracked mut state = vdc.init_state();

let obj = ObjId { id: 1 };
let v0 = SeqNum { value: INITIAL_VERSION };
let id1 = vdc.next_task_id_with_state(Tracked(&mut state));

let task1 = TaskSpec::try_new(vec![(obj, v0)]).unwrap();
let h1 = spawn_task_verified(
    &pool,
    vdc.clone(),
    task1,
    id1,
    Tracked(&mut state),
    || { 42 },
);

let v1 = v0.next_exec();
let id2 = vdc.next_task_id_with_state(Tracked(&mut state));

let task2 = TaskSpec::try_new(vec![(obj, v1)]).unwrap();
let h2 = spawn_task_verified(
    &pool,
    vdc.clone(),
    task2,
    id2,
    Tracked(&mut state),
    || { 99 },
);

let _ = h1.join();
let _ = h2.join();
```

The important usage rule is that callers thread the tracked `VerifiedVdcState`
token through every spawn. There is no weaker stateless overload anymore.

### Cargo-test usage

Cargo tests cannot directly link the Verus-verified `verified_rt` artifact, so
`tests/verified_rt_integration.rs` uses mirror exec types over simplified
primitives (not the optimized substrate):

- `Mutex<bool>` + `Condvar` blocking signal (same as verified_rt)
- `RwLock<HashMap>` (verified_rt uses `DashMap`)
- thread pool + `mpsc` (verified_rt uses `crossbeam-channel`)

That test file validates the runtime pattern with linear chains, diamonds, and
independent tasks.

## 9. March 10, 2026 Simplification

The recent simplification removed a large amount of historical proof structure:

- `verified_rt/committed.rs`
- `verified_rt/signal_fact_sm.rs`
- `verified_rt/signal_protocol.rs`
- `SpawnedTask<T>`
- `spawn_task_verified_with_registration`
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

The biggest structural cleanup is now done: the VDC code is split into
`verified_rt/vdc/vdc_exec.rs`, `verified_rt/vdc/vdc_model.rs`, and
`verified_rt/vdc/vdc_linking.rs`.

The main remaining simplification work is now smaller and proof-local:

- keep the normalized `TaskSpec` boundary stable, so new APIs do not leak
  `unique_obj_ids` and related shape assumptions back out to callers
- keep the scoped `#![deny(unsafe_code)]` boundary intact: proof-heavy modules
  should remain under the lint, while substrate adapters like `pool.rs` and
  `signal.rs` stay outside because Verus `external_body` triggers the
  lint mechanically

Those are follow-up simplifications, not architectural blockers.
