# Typestate-Driven Determinism Verification (SquirrelFS-inspired)

## Context

The verified-vdc project proves deterministic concurrent execution via Hoare-triple preconditions checked by Verus's SMT solver. The task lifecycle (`register_keys -> register_deps -> await -> execute -> signal`) is enforced by `requires` clauses on proof functions. This works, but the enforcement is invisible to the Rust compiler -- calling transitions out of order produces SMT failures rather than type errors.

SquirrelFS (OSDI'24) demonstrates that ordering constraints can be encoded in Rust's type system via **typestate**: different runtime states become different types, transitions consume ownership and return new typed objects, and the compiler rejects code paths that violate the required order. We apply this idea to VDC: the dependency partial order becomes a **token flow** that the type system enforces at compile time.

## Design Overview

Two complementary mechanisms, implemented as an **additive layer** (no existing files modified except `mod.rs`):

1. **TaskHandle\<Phase>** -- a linearly-tracked ghost handle parameterized by lifecycle phase. Transitions consume the handle and return one at the next phase. Skipping a phase is a **type error**.

1. **PendingToken / SignaledToken** -- per-ObjKey linear ghost tokens. Task T1's completion produces `SignaledToken{key}`. Task T2 must hold that token to prove its deps are met. Missing tokens = **precondition violation**. This encodes the dependency partial order in token flow.

### Mapping to SquirrelFS Concepts

| SquirrelFS | VDC Typestate |
|---|---|
| `Inode<Free>` vs `Inode<Init>` | `TaskHandle<Spawned>` vs `TaskHandle<Ready>` |
| Persistence typestate (Dirty/InFlight/Clean) | Dependency typestate (Pending/Signaled per ObjKey) |
| Operational typestate (phase of FS op) | Task lifecycle (Spawned → KeysRegistered → DepsRegistered → Ready → Completed) |
| Transition consumes old, returns new | `proof fn register_deps(tracked self) -> TaskHandle<DepsRegistered>` |
| VFS lock = single owner | Linear `tracked` ownership in Verus |
| Partial order encoded in types | Independent tasks have independent token sets; only dependent tasks share tokens |

## File Structure

```
typestate/
  mod.rs              -- module declarations
  markers.rs          -- zero-sized phase marker types
  task_handle.rs      -- TaskHandle<Phase> + lifecycle transitions
  dep_tokens.rs       -- PendingToken / SignaledToken / ReadinessWitness
  bridge.rs           -- soundness: typestate implies VerifiedSyncExec preconditions
  harness.rs          -- positive + negative test harnesses
```

Root `mod.rs` gets one addition: `pub mod typestate;`

## Implementation Phases

### Phase 1: Markers + TaskHandle

**File: `typestate/markers.rs`**

- Five zero-sized marker types: `Spawned`, `KeysRegistered`, `DepsRegistered`, `Ready`, `Completed`
- Pure ZSTs, no data, no runtime cost

**File: `typestate/task_handle.rs`**

- `tracked struct TaskHandle<Phase>` with ghost fields: `task_id: TaskId`, `registered_keys: Set<ObjKey>`, `dep_keys: Set<ObjKey>`, `next_keys: Set<ObjKey>`, plus `PhantomData<Phase>`
- Transition methods on each phase's impl block:
  - `TaskHandle<Spawned>::new(task_id)` -- constructor
  - `TaskHandle<Spawned>::register_keys(self, keys, next_keys) -> TaskHandle<KeysRegistered>`
  - `TaskHandle<KeysRegistered>::register_deps(self, deps) -> TaskHandle<DepsRegistered>`
  - `TaskHandle<DepsRegistered>::mark_ready_with_witness(self, witness) -> TaskHandle<Ready>` (requires `dep_keys.subset_of(witness.satisfied_keys)`)
  - `TaskHandle<Ready>::complete(self) -> TaskHandle<Completed>`

**Fallback**: If Verus doesn't support `PhantomData` in `tracked struct`, use five separate structs (`TaskHandleSpawned`, `TaskHandleKeysRegistered`, etc.) -- uglier but functionally equivalent.

### Phase 2: Per-Key Dependency Tokens

**File: `typestate/dep_tokens.rs`**

- `tracked struct PendingToken { ghost key: ObjKey }` -- created at key registration
- `tracked struct SignaledToken { ghost key: ObjKey }` -- created by consuming PendingToken
- `tracked struct ReadinessWitness { ghost satisfied_keys: Set<ObjKey> }` -- aggregation
- Key operations:
  - `SignaledToken::from_pending(tracked PendingToken) -> SignaledToken`
  - `SignaledToken::into_witness(tracked self) -> ReadinessWitness`
  - `ReadinessWitness::merge(tracked self, tracked other) -> ReadinessWitness`
  - `ReadinessWitness::empty() -> ReadinessWitness`

**Token flow example** (T1 signals key K, T2 depends on K):

```
T1 registers K      -> PendingToken{K} created
T1 completes         -> PendingToken{K} consumed, SignaledToken{K} produced
T2 receives          -> SignaledToken{K}.into_witness() -> ReadinessWitness{K}
T2 mark_ready        -> requires dep_keys ⊆ witness.satisfied_keys ✓
```

### Phase 3: Bridge Proofs (highest effort)

**File: `typestate/bridge.rs`**

- `lemma_typestate_ready_implies_sync_ready` -- proves `TaskHandle<Ready>` + valid `ReadinessWitness` implies `VerifiedSyncExec::ready_to_execute(task_id)`
- `typestate_schedule_lifecycle` -- full proof function composing typestate transitions with `VerifiedSyncExec` transitions in lockstep, showing they are compatible
- Invariant: `SignaledToken{key: K}` implies `notify_state_tok@.value()[K] == NotifyState::Signaled` in the protocol state (maintained by bridge preconditions)

### Phase 4: Harnesses

**File: `typestate/harness.rs`**

Positive harnesses (should verify):

- Two-task dependency chain (T1 -> T2 via key K)
- Three-task diamond (T1 -> T2, T1 -> T3, independent)
- Multi-object: T1 writes {A,B}, T2 depends on both

Negative harnesses (compile-time or SMT rejection, left commented with explanation):

- Skip `Ready` phase: `TaskHandle<DepsRegistered>::complete()` -- **type error** (no such method)
- Missing witness: `mark_ready_with_witness(empty_witness)` when deps non-empty -- **precondition violation**
- Wrong key in witness: witness has key K1 but deps need K2 -- **precondition violation**

## Key Design Decisions

1. **Additive layer**: No modifications to `SyncSM`, `VerifiedSyncExec`, or any existing proofs. The typestate is a wrapper that calls into existing APIs.

1. **`variable` sharding preserved**: The current `SyncSM` uses one token per field. Per-key tokens are a separate ghost layer, not a VerusSync sharding change. Future work could explore `#[sharding(map)]` for native per-key tokens.

1. **Single-consumer tokens**: In VDC, each `ObjKey` has exactly one successor task (the `next_writer`). So `SignaledToken` is consumed once, not shared. No diamond-dependency issue for a single key.

1. **Ghost-only**: All typestate code is `proof fn` / `tracked`. No runtime overhead. The typestate layer exists purely for compile-time and verification-time enforcement.

## Verification Plan

| Lemma | File | What it proves |
|---|---|---|
| `lemma_typestate_ready_implies_sync_ready` | bridge.rs | Ready + witness -> `ready_to_execute` |
| `lemma_witness_merge_covers_union` | dep_tokens.rs | Merged witnesses cover union of key sets |
| `lemma_empty_witness_covers_empty_deps` | dep_tokens.rs | Empty witness satisfies empty deps |
| `typestate_schedule_lifecycle` | bridge.rs | Full lifecycle typestate + sync transitions compose |
| Harness proofs | harness.rs | Concrete scenarios verify end-to-end |

## Testing

Run Verus on the entire project after each phase:

```bash
cd /home/ubuntu/verified-vdc && verus --crate-type lib mod.rs
```

Success criteria:

- All 105 existing proofs still pass (no regressions)
- New typestate module proofs verify (0 errors)
- Commented-out negative harnesses fail when uncommented (type errors or precondition violations)

## Critical Files Referenced

- `sync/sync_api.rs` -- `VerifiedSyncExec` API the bridge connects to (lines 55-71 for `token_coherent`, `ready_to_execute`)
- `sync/sync_sm.rs` -- `SyncSM` transitions the bridge must be consistent with
- `sync/harness.rs` -- existing harness patterns to follow
- `task_ordering.rs` -- `ordering_preserved` invariant (line 41-51) that typestate must imply
- `types.rs` -- core types reused throughout
