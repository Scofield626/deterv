# sync_rt Trust Reduction Plan

## Purpose

This document records a concrete plan for reducing the `external_body` and
other trusted boundaries in `sync_rt/`, using patterns from the Verus-verified
systems listed in [verus-resource.md](verus-resource.md) together with the
cross-project synthesis in [verus_wisdom.md](verus_wisdom.md).

The goal is not to fully verify `std::thread`, `mpsc`, `RwLock`, or atomics.
The goal is to ensure that protocol semantics are verified, while raw runtime
primitives remain the only trusted substrate.

## Status Snapshot (2026-03-09)

**Verification:** 102 verified, 0 errors. **Tests:** 22 cargo tests passing.

### Commit-gap decision

Phase 6 will use **Approach A: simulation lemma** as the primary closure
argument for the remaining `CommitProof` gap. The worker-side exec path will be
justified by refinement to the already-verified proof lifecycle in
`sync_rt/lifecycle.rs`, rather than by moving `DepState` across the thread-pool
boundary.

Approach B (deferred commit on join) remains a fallback if the simulation
lemma proves insufficient for some call site, and Approach C (tokenized
`DepState`) remains the longer-term structural cleanup path.

### Completed phases

- Phase 0 (semantics): done
- Phase 1 (SignalOnDrop removal, commit-only signal path): done
- Phase 2 (controller boundary model): mostly done
- Phase 3 (local wait trust): done
- Phase 4 (lift VDC delegation methods): done
- Phase 5 (factor VDC slot logic): done
- Phase 6A (simulation lemma): done
- Phase 9 foundation (committed-version token model): done
- Phase 8 (stateful spawn API mandatory): done

### Partially completed phases

- Phase 7 (vstd atomics for `SyncNotify`): atomic part complete; persistent signal-fact invariant landed; final wait bridge deferred
- Phase 9 (committed-version fact / dep-state invariant): proof foundation done; verified lifecycle core landed; fact-batch lifecycle alignment done; exec wiring still pending

### Current external surface inventory

| File | Item | Kind | Count |
|------|------|------|-------|
| signal.rs | `await_one_signal_fact_proof` | external_body proof | 1 |
| vdc.rs | `SyncVdc` struct + 7 trusted exec primitives | external_body | 8 |
| pool.rs | `SyncPool` + `PoolHandle<T>` structs | external_body | 2 |
| pool.rs | `impl SyncPool` + `impl PoolHandle<T>` | external | 2 impl blocks |
| pool.rs | `assume_specification` (submit, join) | assume_spec | 2 |
| signal.rs | `assume_specification` (`spin_loop`) | assume_spec | 1 |
| task.rs | `invoke_task_body` | external_body | 1 |
| **Total** | | | **12 external_body + 2 external + 3 assume_spec** |

### Already verified (wins from prior work)

- `spawn_task_sync`, `spawn_task_sync_with_registration`
- `run_registered_task`, `run_registered_task_with_witnesses`
- `SyncNotify::{new, notify_one, wait}`
- `wait_on_prior_handles`, `notify_successors` (CommitProof-consuming), `notify_successors_for_signal_batch`
- `lifecycle.rs` — simulation lemma + full proof + two-task harness
- `committed.rs` — committed-version tokens + wait-resolution lemmas
- `harness_sync_rt_two_task_chain_via_committed_tokens`
- `lemma_sync_rt_resolved_wait_witnesses_resolve_permit` in `lifecycle.rs`,
  which lets the committed-token proof path avoid the trusted wait wrapper
- `wait_with_signal_fact` / `wait_on_prior_handles` now materialize a
  worker-local batch of per-slot signal facts on the proof-carrying wait path
- raw VDC registration/cleanup helpers are now crate-only, leaving the public
  VDC interface aligned with the stateful proof-carrying path
- All spec/proof functions in `vdc.rs` (registration model, witnesses, etc.)
- worker-side slot identity is threaded through concrete registration bundles,
  so the proof-carrying worker path now carries exact slots together with exact
  handles

### Remaining gaps

1. **Wait-side ghost bridge remains trusted:** `await_one_signal_fact_proof`.
   This is no longer an atomic-wrapper limitation. The missing piece is a
   proof-carrying committed-version fact or dep-state invariant.
   The proof-side token substrate now exists, but the last exec-wiring attempt
   was reverted after it broke verification. The remaining work is still exec
   wiring from that proof substrate.
   The new guidance from `verus_wisdom.md` suggests that the final handoff
   should be modeled as a persistent/read-many fact inside `SyncNotify`, not as
   a linear token physically moved to each waiter.
1. **VDC lock/map substrate remains trusted:** the remaining `external_body`
   items are concentrated in `SyncVdc` lock/map operations.
1. **Opaque user callback remains trusted:** `invoke_task_body`.

## Current Problems (ranked by severity)

1. **Wait bridge still trusted in exec.** `await_one_signal_fact_proof`
   remains the one local ghost jump from observed signal facts to
   `resolved(...)`. This is now a committed-state handoff problem, not an
   atomic API problem. The proof-side committed-token model exists; the proof
   side can already use it through a verified lifecycle core, and the worker
   wait loop now materializes local signal facts, but that fact layer is not
   yet threaded through `SyncNotify` into the final dep-state bridge.

1. **VDC substrate still dominates the trust surface.** The remaining
   `external_body` items are concentrated in `SyncVdc` lock/map primitives.
   The public VDC surface is now narrower, but the underlying substrate trust
   count is unchanged.

1. **Application callback stays opaque.** `invoke_task_body` is still a
   trusted wrapper around user code.

The net effect is better than the starting point: protocol sequencing is now
verified, while the remaining trust is concentrated in runtime substrate and
one local wait-side ghost bridge.

## Lessons From Other Verus Systems

### Anvil

Reference: <https://github.com/anvil-verifier/anvil>

Anvil does not try to verify native async execution directly. It models the
controller and environment as explicit state machines, then proves safety and
liveness over those transitions.

Implication for `sync_rt`:

- Do not try to verify a real thread pool or channel protocol directly.
- Verify an abstract scheduler and task protocol instead.
- Treat runtime wakeups and scheduling as a refinement target, not as the
  primary proof object.

### IronKV and Verified Node Replication

References:

- <https://github.com/verus-lang/verified-ironkv>
- <https://github.com/verus-lang/verified-node-replication>

These systems rely on refinement from a simpler protocol or sequential model to
concurrent execution.

Implication for `sync_rt`:

- `sync_rt` should refine the already-verified lifecycle and commit protocol.
- We should not maintain a second, largely trusted formulation of the same
  register -> wait -> execute -> signal behavior.
- The trusted shell should be a small implementation boundary under a verified
  protocol, not a duplicate protocol.

### Verified Memory Allocator and VeriSMo

References:

- <https://github.com/verus-lang/verified-memory-allocator>
- <https://github.com/microsoft/verismo>

These projects push concurrency and ownership reasoning into tracked
permissions, ghost state, and proof-carrying APIs, rather than trusting large
exec wrappers.

Implication for `sync_rt`:

- Replace global trusted claims with local witnesses.
- Model registration, waiting, and signaling obligations as tracked resources.
- Use proof-carrying handles or obligations instead of one large trusted lemma.

### CortenMM

Reference: <https://github.com/TELOS-syslab/CortenMM-Artifact>

CortenMM uses compartmental proofs: separate concurrency-control reasoning from
functional correctness.

Implication for `sync_rt`:

- Separate controller/scheduler correctness from commit correctness.
- Keep `commit_effects` and `CommitProof` as the functional core.
- Add a separate verified layer for dependency registration and wakeup
  obligations.

### vOSTD

Reference: <https://github.com/asterinas/vostd>

vOSTD focuses on a sound safe API boundary over an unsafe or unverified
implementation substrate.

Implication for `sync_rt`:

- Make the `sync_rt` module boundary proof-carrying.
- Name trusted facts explicitly and keep them small.
- Avoid opaque predicates that hide an unmodeled implementation relation.

### Additional guidance from `verus_wisdom.md`

The synthesis document suggests several changes that are directly relevant to
the remaining `sync_rt` work:

- **Persistent fact over linear token for wait bridging.** One committed slot
  may unblock multiple successor tasks, so the final wait/signal handoff should
  look like a deposit/guard pattern with a persistent per-slot fact, not a
  one-shot token withdrawal.
- **Transactional worker interface.** A `RegisteredTaskCursor`-style API would
  let us verify concurrency control (`wait`, `cleanup`, `signal`) separately
  from task-body execution.
- **Shared-vs-local split.** Keep the registration bundle and witness batches
  thread-local; treat `SyncNotify` and the VDC slot table as the only shared
  substrate.
- **Context pruning by module split.** `sync_rt/vdc.rs` is large enough that
  further splitting into `vdc_exec`, `vdc_model`, and slot-linking lemmas is
  likely worthwhile.
- **EPR is optional, not central.** The current slot/version arithmetic is not
  a good EPR target, so this should stay a fallback for isolated relational
  subproblems only.

## Design Principles

1. Trust primitives, not protocol steps.

   - Trusted: atomic load/store semantics, `RwLock`/`HashMap` internals,
     channel send/recv, thread spawn/join.
   - Verified: task registration semantics, dependency resolution,
     task-id freshness, commit-before-signal ordering.

1. Every exec handle should have a ghost meaning.

   - A prior handle should correspond to a ghost dependency obligation.
   - A next handle should correspond to a ghost signal obligation.

1. Keep the verified protocol single-sourced.

   - Reuse `CommitProof`, `commit_and_prove`, and the existing lifecycle ideas.
   - Avoid maintaining parallel trusted explanations for the same invariants.

## Target Trust Boundary

After the refactor, the intended trust boundary is:

- Trusted substrate:
  - `SyncNotify` atomic operations
  - `SyncVdc` lock/map internals
  - `SyncPool` thread and channel internals
- Verified protocol:
  - registration semantics
  - task-id freshness
  - wait obligations and dependency resolution
  - commit-before-signal ordering
  - cleanup preservation arguments

This is the same pattern used by the systems above: a narrow implementation
shell under a proof-carrying interface.

## Proposed Architecture

### 1. Add a verified sync runtime model

Introduce a model layer for `sync_rt` rather than relying on comments inside
`external_body` exec functions.

Options:

- Add `sync_rt/model.rs` with a tracked controller state and signal obligations.
- Or extend the tokenized path in `sync/tokenized/` so that runtime-visible
  registration and signaling also have tokenized witnesses.

The model should track at least:

- highest registered version per object
- completed task IDs
- per-task dependency obligations
- per-task signal obligations for successor slots
- freshness of newly allocated task IDs

### 2. Turn registration into a proof-carrying API

Replace the old raw registration boundary with one that
returns exec handles plus tracked evidence.

Sketch:

```rust
pub tracked struct RegistrationWitness {
    pub tracked permit: Permit,
    pub tracked controller_after: DepControllerLike,
    pub ghost wait_witnesses: Map<ObjId, WaitWitness>,
    pub ghost signal_obligations: Map<ObjId, SignalObligation>,
}
```

Desired meaning:

- `wait_witnesses[obj]` explains what ghost dependency the corresponding prior
  handle stands for.
- `signal_obligations[obj]` explains what ghost post-commit signal the
  corresponding next handle stands for.

This removes the need for a global trusted jump from "all waits returned" to
`all_deps_resolved`.

Current status:

- the proof-side registration layer now bundles the permit/controller pair with
  per-object wait witnesses and signal obligations
  (`SyncRtRegistrationWitness`)
- `spawn_task_sync_with_registration` now carries that witness bundle across
  the pool submission boundary
- the worker path can now consume registration-derived wait/signal witness
  batches inside the submitted closure
- the default exec registration layer still does not return those witnesses
  together with the actual handles

### 3. Replace global await trust with local wait witnesses

Current state:

- `await_deps_proof` in `sync_rt/signal.rs` is trusted for the full permit.

Planned state:

- introduce a small trusted rule for a single wait-handle return
- prove a lemma that folds all returned wait witnesses into
  `all_deps_resolved`

Sketch:

```rust
pub tracked struct WaitWitness {
    pub ghost obj: ObjId,
    pub ghost ver: SeqNum,
}

pub proof fn wait_returned_implies_resolved(
    witness: WaitWitness,
    dep_state: DepState,
)
    ensures resolved(dep_state, witness.obj, witness.ver)
```

The trusted fact should be local to one handle. The "all deps are resolved"
claim should be derived in verified code by iterating over the witness set.

### 4. Restore `CommitProof` to the only signal path

Current state:

- `notify_successors` requires `CommitProof`, but `spawn_task_sync` still
  performs the notify in trusted exec code.

Planned state:

- successful execution produces `CommitProof`
- only code with that proof may discharge signal obligations

What should not remain is the current split between the proof-carrying signal
API and the trusted exec-only signal path.

### 5. Give `next_task_id` and `well_formed` real meaning

Current state:

- `well_formed()` now constrains an uninterpreted `registered_view`
- `next_task_id()` records the returned ID in a ghost `allocated_task_ids` view
- task ID uniqueness still relies operationally on the atomic counter plus the
  debug assertion

Planned state:

- `well_formed()` states a relation between the exec VDC and tracked state
- `next_task_id()` returns an ID together with a tracked freshness witness, or
  consumes/updates a tracked allocator token

This is important because task-id freshness is part of the proof protocol, not
just a debug aid.

### 6. Keep the pool external, but demote it to a scheduler substrate

The resource survey strongly suggests that verifying a real shared thread pool
is not the right target.

Therefore:

- keep `SyncPool` external
- stop letting the pool boundary carry protocol meaning
- require all protocol steps to happen in verified wrappers around the pool

This follows the same strategy used in systems that abstract scheduling and
message passing rather than proving native runtime internals.

## Phased Plan (remaining work)

Phases 0–1 are complete. Phase 2 is mostly complete. Phases 3, 4, 5, 6A, and 8
are complete. Phase 7's atomic conversion is complete. Phase 9's proof-side
committed-token foundation is also complete; the remaining work is to wire that
foundation through the exec notify/wait path.

### Phase 4: Lift VDC delegation methods (LOW effort, LOW risk)

**Problem #2.** Three `_with_state` methods are external_body but only
delegate + update ghost state.

**Deliverables:**

- Make `next_task_id_with_state` verified: call `next_task_id()` (stays
  external_body), then update `SyncVdcState` in a proof block.
- Make `register_task_bundle_with_state` verified around the slot/handle
  registration primitive, then update `SyncVdcState` in a proof block.
- Make `remove_prior_with_state` verified: call `remove_prior()` (stays
  external_body), then prove ghost preservation.

**Pattern:**

```rust
pub fn foo_with_state(&self, ..., Tracked(state): Tracked<&mut SyncVdcState>)
    requires self.state_matches(*old(state)), ...
    ensures  self.state_matches(*state), ...
{
    let result = self.foo(...);  // external_body primitive
    proof { /* ghost state update — verified */ }
    result
}
```

**Prerequisite:** Strengthen the registration primitive ensures to describe the
registered-view update (add postcondition relating old/new `registered_view`).
This is the only spec change needed.

**Exit criteria:** 3 fewer external_body → 14 remaining.

**Files:** `sync_rt/vdc.rs`

### Phase 5: Factor VDC slot logic out of external_body (MEDIUM effort, LOW risk)

**Problem #3.** The VDC registration primitive mixes verified-able slot logic with lock ops.

**Deliverables:**

- Extract a verified spec/exec function `compute_slots(obj_versions, initial_version) -> (prior_keys, next_keys)` that decides which (obj, seq)
  pairs need prior handles and which need next handles.
- Reduce the registration primitive to: lock → for each slot call `get_or_create`
  → unlock. The slot decision is made by verified code.
- `get_or_create` stays external_body (irreducible: lock + map insert).

**Current status:** done. The worker path now carries exact slots together with
exact handles, the wait/notify wrappers require that alignment, and
`compute_slots` is verified again.

**Exit result:** only lock+map mutation remains external_body in the VDC slot
selection path.

**Files:** `sync_rt/vdc.rs`

### Phase 6: Close the CommitProof gap (MEDIUM effort, MEDIUM risk)

**Problem #1.** The exec worker signals without a `CommitProof`.

Three approaches exist, but this project now chooses **Approach A** as the
primary implementation path.

**Approach A — Simulation lemma (chosen path):**
Prove that the exec worker's register→wait→body→signal sequence is
structurally identical to `lifecycle_with_sync_rt_controller`, which does
produce and consume a `CommitProof`. This is a proof-level argument that
the exec path refines the verified lifecycle. No exec code changes needed.

- Add a lemma: "for any task that follows the register→wait→body→signal
  sequence, there exists a valid `CommitProof` for its writes."
- Use that lemma as the semantic justification for
  `notify_successors_for_signal_batch`.
- This closes the argument without threading `DepState` across the pool.

**Approach B — Deferred CommitProof on join (fallback only):**
The worker produces a `DeferredCommitToken` (ghost). The caller thread,
which holds `&mut DepState`, redeems it at `PoolHandle::join` time by
calling `commit_and_prove`. Commit happens on the join side, not the
worker side. Signals are justified by the simulation lemma.

**Approach C — Tokenized DepState (NR pattern, long-term only):**
Split `DepState` into per-task ghost tokens using a tokenized state machine.
Registration produces a commit-right token; the worker carries it across
the pool boundary and calls `commit_and_prove` locally. This is the
cleanest solution but requires significant refactoring of `DepState`.

**Status:** done via Approach A.

**Exit criteria:** No structural trust argument needed for commit-before-signal;
the worker-side signal step is justified by the simulation lemma refining the
verified lifecycle.

**Files:** `sync_rt/lifecycle.rs`, `sync_rt/task.rs`, `sync_rt/signal.rs`

### Phase 7: vstd atomics for SyncNotify (HIGH effort, HIGH risk)

**Problem #4.** `SyncNotify` wrapped raw `AtomicBool` via external_body.

**Deliverables:**

- Replace `core::sync::atomic::AtomicBool` with
  `vstd::atomic_ghost::AtomicBool<_, GhostState, Inv>`.
- Design the ghost invariant: "if flag == true, then a proof-carrying
  predecessor-committed fact is stored in the atomic."
- `notify_one` stores `true` + deposits the proof fact.
- `wait` loads `true` + obtains the corresponding proof witness.
- the old per-witness bridge should disappear once the fact-based path becomes
  fully proof-carrying.

**Prerequisites:**

- Understand `vstd::atomic_ghost` API and `InvariantPredicate` trait.
- Verify that one-shot ownership-transfer semantics are expressible.
- Check that `vstd::atomic_ghost::AtomicBool` can be wrapped in `Arc`
  (needed for handle sharing).

**Investigation result:** `vstd::atomic_ghost` is expressive enough for the
one-shot transfer pattern itself. The blocker is not the atomic API; it is the
absence of a committed-version fact that can be deposited at notify time and
later exposed to waiters in a proof-carrying way.

**Status:** atomic part complete; final bridge not removed.

- `SyncNotify::{new, notify_one, wait}` now use
  `vstd::atomic_ghost::AtomicBool` under a meaningful per-slot signal-token
  invariant.
- `SyncNotify::inspect_signal_state()` now exposes a guard-like proof reader
  for the current ready bit plus a pure read-only view of the stored signal
  fact.
- The raw-atomic `external_body` cluster is gone.
- the remaining trusted wait bridge is now directly fact-based; eliminating it
  still requires a proof-carrying committed-version handoff, not additional
  atomic work.

**Exit criteria:** 4 fewer external_body are already gone. The last one is not
reachable without introducing a committed-version fact or a global dep-state
invariant.

**Files:** `sync_rt/signal.rs`

### Phase 8: Make stateful API mandatory (LOW effort, LOW risk)

**Problem #5.** Default `spawn_task_sync` bypasses proof-carrying path.

**Deliverables:**

- Add `Tracked<&mut SyncVdcState>` parameter to `spawn_task_sync`.
- Remove the non-stateful overload.
- Update docs/examples to use the state token.

**Prerequisite:** Phase 4 (so `_with_state` methods are verified).

**Status:** done.

**Exit criteria:** Every spawn path threads the tracked controller token.

**Files:** `sync_rt/task.rs`, `docs/sync_rt_design.md`

### Phase 9: committed-version fact / dep-state invariant (HIGH effort, HIGH risk)

**Problem #1 remainder.** The proof side now knows what a successful signal
means, but the exec wait path still has no proof-carrying artifact to consume.

**Foundation now implemented:**

- `sync_rt/committed.rs` derives per-object committed-version tokens from
  `CommitProof`
- those tokens can be matched against successor wait witnesses
- the two-task harness proves that committed tokens are sufficient to discharge
  the successor wait on the proof side
- `lifecycle.rs` now has a verified core lemma that folds such resolved wait
  witnesses into `all_deps_resolved` without any per-witness trusted bridge
- `sync_rt/signal.rs` now stores a persistent per-slot signal token in the
  `SyncNotify` atomic invariant and exposes `inspect_signal_state()` as the
  local proof reader for that state
- `sync_rt/signal.rs` now also materializes a worker-local batch of per-slot
  signal facts on the proof-carrying wait path
- `sync_rt/signal.rs` now routes the remaining trusted bridge through those
  signal facts at the batch level
- `sync_rt/lifecycle.rs` now consumes that same signal-fact batch shape via a
  verified batch adapter, instead of relying directly on the older per-witness
  bridge in the lifecycle proof

**Refined direction from `verus_wisdom.md`:**

- keep the current committed-token layer as a proof substrate
- do **not** try to hand a linear token directly to every waiter
- instead, deposit a persistent per-slot signal fact into `SyncNotify` at
  notify time and let waiters obtain read-only proof guards for that fact
- this matches the deposit/guard pattern used by Verus atomic invariants and
  fits the fan-out shape of sync-rt signals better than one-shot withdrawal

**Still remaining:**

- connect `CommitProof` to a persistent per-slot signal fact at notify time
- let `wait()` recover a proof guard for that fact on the success path
- remove `await_one_signal_fact_proof`

**Status:** proof foundation done; one exec-wiring attempt was reverted; the
lifecycle now matches the signal-fact batch bridge shape used by the worker
wait path; the recommended next attempt is still the persistent-fact/guard
design, not direct linear-token transport.

**Files:** `sync_rt/committed.rs`, `sync_rt/lifecycle.rs`, `sync_rt/signal.rs`

______________________________________________________________________

## Priority & Execution Order

| Phase | Effort | Trust reduction | Risk | Depends on |
|-------|--------|-----------------|------|------------|
| P4: Lift VDC delegators | Low | 3 external_body → verified | Low | — |
| P5: Factor VDC slot logic | Medium | Shrink external_body bodies | Low | — |
| P6A: Simulation lemma | Medium | Closes CommitProof argument | Medium | P4, P5 |
| P8: Mandatory stateful API | Low | Closes bypass path | Low | P4 |
| P7: vstd atomics | Done except final bridge | 4 external_body removed; 1 wait bridge remains | High | verifier/vstd support |
| P9: committed-version fact / dep-state invariant | Partial | Proof substrate done; persistent-fact exec wiring removes final wait bridge | High | P6A |
| P6C: Tokenized DepState | High | Structural improvement / full token split | High | P9 optional foundation |

**Chosen order:** P4 → P5 → P6A → P8 → P7(atomics) → P9 foundation → P9 persistent-fact exec wiring → P6C

## Scorecard

| Metric | Now | After P4 | After P5 | After P7 | After P9 wiring | Floor |
|--------|-----|----------|----------|----------|----------|-------|
| external_body | 12 | done | done | 12 | 11 if the final wait bridge is removed | 9\* |
| external impls | 2 | 2 | 2 | 2 | 2 | 2 |
| assume_spec | 3 | 3 | 3 | 3 | 3 | 3 |
| Verified items | 104 | done | done | 104+ | 104+ | — |
| CommitProof gap | Closed by P6A | Closed | Closed | Closed | Closed | Closed |

\*Current floor estimate = pool structs (2) + pool impls (2) + assume_specs (3)

- invoke_task_body (1) + the one wait-bridge proof if it remains (1).
  The exact floor depends on whether the final wait-side bridge is eliminated.

## Open Questions

1. Plain tracked structs vs. tokenized state-machine for long-term DepState?
   (Plain tracked is simpler; tokenized enables per-task ghost tokens.)
1. Should the same proof-carrying controller API cover both `runtime/` and
   `sync_rt/`, or should `sync_rt/` remain the sole proof-oriented path?
1. Phase 7 answer: `vstd::atomic_ghost::AtomicBool` is sufficient for the
   one-shot transfer pattern. The remaining question is how to attach a
   persistent per-slot committed fact to that invariant so the final wait
   bridge becomes proof-carrying.
1. Phase 9 foundation answer: per-object committed-version tokens can be
   derived from `CommitProof` and can discharge successor wait witnesses in
   proof. The remaining question is how to reinterpret that substrate as a
   persistent signal fact and expose it through the exec `SyncNotify` path.

## Source Notes

This plan is based on the project references and synthesis recorded in:

- [verus-resource.md](verus-resource.md)
- `sync_rt/task.rs`
- `sync_rt/signal.rs`
- `sync_rt/vdc.rs`
- `sync/pessimistic/`
- `sync/tokenized/`
