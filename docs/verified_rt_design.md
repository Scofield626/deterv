# verified_rt Design Specification

Deterministic concurrent execution runtime verified in Verus.

## 1. Purpose

`verified_rt` is the verified implementation of the deterministic-execution
framework described in `design.tex`. It uses OS threads, a fixed-size thread
pool, and one-shot blocking signals instead of async/await primitives, making
the exec code visible to the Verus verifier.

The point is not to verify `std::thread` or channels. The point is to make the
runtime structure inspectable enough that Verus can check the correspondence
between:

- the concrete exec lifecycle: register → wait → body → signal
- the ghost lifecycle: `register_task` → `all_deps_resolved` → `commit_effects` → successor wakeup

## 2. Proof Architecture

### Layered refinement diagram

```
┌─────────────────────────────────────────────────────────────────────┐
│                     DETERMINISM THEOREM                             │
│  α(dep_state) = sequential_execution(log)                          │
│  where α(s) = ExecutionState { s.head, s.completed_tasks }          │
│  refinement.rs: lemma_per_object_lifting, theorem_deterministic_... │
├─────────────────────────────────────────────────────────────────────┤
│                                                                     │
│  L0  FRAMEWORK CONTRACT (reusable, runtime-independent)             │
│  ┌───────────────────────────────────────────────────────────────┐  │
│  │  Spec:   DepState, TaskPermit, resolved(s, obj, ver)              │  │
│  │  Contract: commit_effects(dep_state, permit)                  │  │
│  │    pre:  ∀ (obj,ver) ∈ permit.deps. resolved(dep_state,obj,ver)│  │
│  │    post: ∀ obj ∈ permit.writes. head[obj] = old(head[obj]) + 1│  │
│  │  Theorem: per-object monotonic advancement → global refinement │  │
│  └───────────────────────────────────────────────────────────────┘  │
│                              ▲                                      │
│                              │ instantiates                         │
│  L1  PESSIMISTIC PROTOCOL (reusable within pessimistic control)     │
│  ┌───────────────────────────────────────────────────────────────┐  │
│  │  Ghost:  DepController (per-object registered version tracker) │  │
│  │  Lemma:  register_task preserves controller_inv               │  │
│  │  Lemma:  commit_and_prove wraps commit_effects + proof token  │  │
│  │  Inv:    controller_inv(ctrl, dep_state)                      │  │
│  │          — registered versions ≥ head versions                │  │
│  └───────────────────────────────────────────────────────────────┘  │
│                              ▲                                      │
│                              │ direct spawn proof                   │
│  L2  RUNTIME REFINEMENT (specific to verified_rt)                   │
│  ┌───────────────────────────────────────────────────────────────┐  │
│  │  Per-object write permit commits: ConcurrentRtState               │  │
│  │    — ObjInvariant (AtomicInvariant<GhostVarAuth>) per object  │  │
│  │    — WritePermit distributed at registration, committed by      │  │
│  │      worker via commit_one / commit_effects_concurrent        │  │
│  │                                                               │  │
│  │  Signal-fact protocol: SignalFactSM + SignalFactCtx           │  │
│  │    — persistent committed facts for waited-dep resolution     │  │
│  │    — justifies non-initial dependency coverage                │  │
│  │                                                               │  │
│  │  Coordinator distributes write permits from write_permit_pool:            │  │
│  │    register_task_concurrent → (exec_bundle, invariants, permits)│  │
│  │  Worker proves ordering at commit time:                       │  │
│  │    commit_effects_concurrent(store, permits) advances versions  │  │
│  └───────────────────────────────────────────────────────────────┘  │
│                              ▲                                      │
│                              │ structural correspondence (trusted)  │
│  L3  TRUSTED EXEC SUBSTRATE                                        │
│  ┌───────────────────────────────────────────────────────────────┐  │
│  │  spawn_task_verified_concurrent:                              │  │
│  │    register → distribute permits → submit to pool               │  │
│  │  run_registered_task_concurrent:                              │  │
│  │    wait → body(store) → commit_effects_concurrent → signal   │  │
│  │  TrustedPool:          crossbeam-channel thread pool          │  │
│  │  TrustedVdc:           DashMap-backed slot table              │  │
│  │  TrustedNotify:        Mutex+Condvar one-shot signal          │  │
│  │  CommitStore:          trusted store trait (StoreHandle<S>)   │  │
│  └───────────────────────────────────────────────────────────────┘  │
│                                                                     │
└─────────────────────────────────────────────────────────────────────┘
```

### How the layers compose

1. **L0** defines what determinism means: `commit_effects` advances
   per-object versions monotonically; the lifting lemma shows this equals
   sequential execution.

1. **L1** instantiates L0 for pessimistic scheduling: a `DepController`
   tracks registered versions, `register_task` constructs the right `TaskPermit`,
   and `commit_and_prove` wraps `commit_effects` with a `CommitProof` token.

1. **L2** proves the per-object concurrent commit.
   `ConcurrentRtState` distributes `WritePermit` tokens at registration;
   workers call `commit_effects_concurrent` which opens each object's
   `AtomicInvariant` and advances the version via `GhostVar` authority.
   The per-object write permit commits refine to `advance_head`. The
   signal-fact protocol provides the persistent committed facts needed
   to justify non-initial dependency coverage.

1. **L3** is the exec shell. Ghost state is erased at runtime (`Tracked<T>`
   = `PhantomData<T>`). The worker body (`wait → cleanup → body → signal`)
   is still a small, structurally auditable trusted shell around the now
   explicit spawn-boundary ghost transition.

### Formal theorem statements

**Abstraction function** (`refinement.rs`):

```
α(dep_state) = ExecutionState {
    object_versions: dep_state.head,
    executed_tasks:  dep_state.completed_tasks
}
```

**Lifting lemma** (`lemma_per_object_lifting`):

```
∀ obj. α(dep_state).get_version(obj) = sequential_execution(log).get_version(obj)
∧ dep_state.completed_tasks = log_task_ids(log)
⟹ α(dep_state) = sequential_execution(log)
```

**Determinism theorem** (`theorem_deterministic_execution`):
Same preconditions as lifting lemma; same conclusion. Any ghost state
satisfying per-object version correctness abstracts to the sequential
execution.

**Determinism corollary** (`corollary_execution_determinism`):

```
∀ dep_state₁, dep_state₂.
  (both satisfy per_object_version_correct for same log)
  ⟹ α(dep_state₁) = α(dep_state₂)
```

**Inductive discharge** (`lemma_inductive_n_tasks`):
For any valid execution trace (each step applies `advance_head` with the
transaction's write set), `per_object_version_correct` holds for the final
state. This genuinely discharges the determinism theorem's precondition for
N-task executions via induction over the trace.

**Schedule independence** (`lemma_adjacent_swap_preserves_execution`):
Swapping adjacent independent transactions (disjoint write sets) in the log
preserves `sequential_execution`. By transitivity, any permutation reachable
by independent adjacent swaps yields the same result.

The abstraction function is a direct projection — no hidden computation. The
lifting lemma is pointwise: per-object equality implies global equality. The
inductive lemma closes the loop by showing that `commit_effects` at each step
produces exactly the sequential execution's version.

### Trust model

The boundary between verified and trusted is deliberate:

| What | Trust status | Justification |
|------|-------------|---------------|
| L0 framework contract | **verified** | Verus checks all specs, pre/postconditions, and the refinement theorem |
| L1 protocol invariants | **verified** | Verus checks `controller_inv` preservation across register + commit |
| L2 per-object write permit commits | **verified** | Verus checks `commit_one` opens `ObjInvariant`, advances `GhostVar` version; `commit_effects_concurrent_ghost` composes per-object proofs |
| L2 signal-fact protocol | **verified** | Tokenized state machine with machine-checked invariant preservation |
| L3 exec↔ghost correspondence | **trusted** | Spawn does concrete registration before submit; worker remains the small `wait → cleanup → body → signal` shell |
| L3 blocking primitives | **trusted** | `std::sync::Mutex`, `Condvar`, `crossbeam-channel`, `DashMap` |
| User-supplied task body | **orthogonal** | Opaque to the protocol; determinism is about ordering, not content |

This matches the standard Verus systems pattern (IronKV, Anvil, verified-node-replication):
verify the ghost protocol end-to-end, trust the OS/concurrency substrate.

### Key proof obligations discharged

| Obligation | Where discharged | Method |
|-----------|-----------------|--------|
| Per-object monotonic head advancement | L0 `commit_effects` | Linear `TaskPermit` consumed; head bumped by +1 per written object |
| No double-commit | L0 `commit_effects` | `TaskPermit` is linear (consumed once) |
| Worker commit advances written versions | L2 `commit_effects_concurrent` | Per-object `commit_one` via `AtomicInvariant`; `lemma_reassemble_commit_step` proves composition |
| Non-initial dependency coverage is justified | L2 signal-fact protocol | `SignalFactCtx` persistent facts cover versions up to `head[obj]` |
| Registration matches unified runtime state | L2 VDC registration helper | Concrete VDC registration facts are lifted into the new `registered` map for written objects |
| Commit proof advances written versions | L1 `commit_and_prove` | `CommitProof.new_versions[obj] = head_version(old_head, obj).next_spec()` |
| Controller invariant preserved | L1 `lemma_commit_preserves_controller_inv` | After commit, registered ≥ new head for all objects |
| Global determinism | L0 `determinism_theorem` | Lifting lemma: per-object correctness → `abstraction(ghost) = sequential(log)` |

### Dependency resolution: the two-case split

The signal-fact protocol is the key innovation that eliminates the need for a
trusted await-to-resolved bridge:

```
Dependency (obj, ver) in TaskPermit.deps
         │
         ├─ ver = INITIAL_VERSION
         │   └─ resolved directly from dep_state.head
         │      (initial_obj_versions_resolved)
         │
         └─ ver > INITIAL_VERSION
             └─ resolved from SignalFactCtx.committed_keys
                (predecessor recorded committed fact after its commit)
                (signal_fact_ctx_covers_non_initial_obj_versions)
```

Both cases feed into `lemma_verified_rt_signal_fact_ctx_resolve_permit`, which
derives `all_deps_resolved(dep_state, permit)` — the precondition for
`commit_effects`.

## 3. Concrete Task Lifecycle

Every task follows the same shape:

```
Coordinator (sequential)          Worker (concurrent, on pool thread)
─────────────────────────         ──────────────────────────────────
spawn_task_verified_concurrent:
  1. register in VDC slot table
  2. distribute WritePermit tokens
  3. submit closure to pool  ───→  run_registered_task_concurrent:
                                     4. wait on predecessor signals
                                     5. cleanup spent slots
                                     6. execute body(store) → writes
                                     7. commit_effects_concurrent
                                        (store.apply + ghost permits)
                                     8. signal successor slots
```

The ghost ordering proof is constructed at worker time (step 7): each object's
`WritePermit` is advanced through its `ObjInvariant` via `commit_one`. The
coordinator only distributes write permits from `ConcurrentRtState.write_permit_pool` at
registration; initial-version write permits come from the pool, non-initial ones
are received from predecessor signals.

## 4. Public API Surface

| Item | Description |
|------|-------------|
| `TrustedPool`, `PoolHandle<T>` | Thread pool + join handle |
| `TrustedNotify` | One-shot blocking signal |
| `TrustedVdc`, `TrustedVdcState`, `TaskSpec` | Slot controller, tracked VDC state, normalized task input |
| `ConcurrentRtState` | Per-object invariants + write permit pool for worker-side commits |
| `CommitStore`, `StoreHandle<S>` | Trusted store trait + handle wrapper |
| `InMemoryStore` | Sample `CommitStore` implementation |
| `spawn_task_verified_concurrent` | Joinable spawn entrypoint (distributes write permits, submits to pool) |

The public tracked tokens are `TrustedVdcState` (VDC registration state) and
`ConcurrentRtState` (per-object invariants and write permit pool). The coordinator
threads both through successive `spawn_task_verified_concurrent` calls.

Implementation details for the concurrent commit mechanism are documented in
[`concurrent-commit-effects-design.md`](concurrent-commit-effects-design.md).

## 5. Verification Status

- **103 verified, 0 errors** (Verus)
- **23 tests passing** (cargo test)

### Verification effort by layer

| Layer | Spec | Proof | Exec | Total | Trusted annotations |
|-------|-----:|------:|-----:|------:|---------------------|
| L0 Framework | 265 | 672 | 18 | 955 | 0 |
| L1 Protocol | 83 | 647 | 0 | 730 | 0 |
| L2 Refinement | 364 | 882 | 21 | 1267 | 0 |
| L3 Exec substrate | 57 | 117 | 419 | 593 | 14 `external_body`, 2 `external`, 3 `assume_specification` |
| **Total** | **769** | **2318** | **458** | **3545** | |

Line counts exclude blanks and comments. "Spec" = spec functions, invariants,
requires/ensures. "Proof" = proof functions, inductive lemmas, assert-by
blocks. "Exec" = runtime functions including `external_body` wrappers.

**Key ratios:**

- Proof-to-exec: **5.1 : 1** (2318 proof / 458 exec)
- Verified (spec + proof) share: **87%** of non-blank lines
- Trusted exec share: **12%** (419 exec lines in L3, of which ~150 are
  `external_body` stubs wrapping OS/crate primitives)

### Trusted footprint breakdown

| Component | Trusted pieces | Reason |
|-----------|---------------|--------|
| `pool.rs` | 2 `external_body`, 2 `external`, 3 `assume_specification` | `crossbeam-channel` + `std::thread` |
| `vdc/vdc_exec.rs` | 6 `external_body` | `DashMap` slot table |
| `task.rs` | 1 `external_body` | Opaque user closure |
| `signal.rs` | 4 `external_body` | `Mutex` + `Condvar` blocking |

Trusted external crates: `dashmap` 6 (VDC map), `crossbeam-channel` 0.5
(pool queue), `std::sync::{Mutex, Condvar}` (signal), `std::thread` (pool
workers).

### Running verification

```bash
scripts/verus-check.sh
```

## 6. What the Paper Claims vs. What Is Verified

`design.tex` presents `commit_effects` as the central boundary contract and
the lifting lemma / determinism theorem as the top-level result. It
deliberately omits implementation-level mechanisms. This section documents
where the implementation goes beyond the paper's story and where the paper's
claims require qualification.

### Signal-fact protocol: beyond the paper

`design.tex` treats dependency resolution as a precondition of
`commit_effects` and says "the runtime resolution mechanism (blocking or
validation) is trusted but unverified" (line 58). The paper does not describe
*how* the verified spawn path justifies non-initial dependency coverage.

In the implementation, this is the signal-fact protocol's job.
`SignalFactSM` is a tokenized state machine with `#[sharding(persistent_map)]`
on its `committed` field, so once a fact `(obj, ver)` is recorded it can never
be revoked. After each ghost commit, the coordinator records successor
versions as persistent committed facts. The direct spawn proof then uses those
facts, together with the public `head` preconditions, to justify the required
coverage for non-initial dependencies without trusting the runtime's blocking
mechanism.

**Why `committed` is `Map<(ObjId, SeqNum), ()>` and not a `Set`.**
Verus's `tokenized_state_machine!` macro offers `#[sharding(persistent_map)]`
but has no `#[sharding(persistent_set)]` strategy. Persistent tokens must be
map entries. The `()` value is a dummy — only key membership matters, so the
field is logically a set of `(ObjId, SeqNum)` pairs encoded as a map.

An alternative encoding `Map<ObjId, SeqNum>` (value = committed version) would
simplify some lookups, but `persistent_map` union semantics require that new
and existing values for the same key agree. Because a single object can be
committed at multiple versions across successive tasks, the union would
conflict on the second commit for the same `ObjId`. The tuple-keyed map avoids
this by giving each `(obj, ver)` pair its own independent entry.

This is a genuine contribution beyond the paper: it shrinks the trusted
boundary by replacing a trusted await-to-resolved bridge with machine-checked
persistent tokens. The paper's claim that resolution is "trusted but
unverified" is conservative — the implementation actually verifies the
resolution path for the pessimistic case.

### `commit_effects` now has both `proof fn` and `exec fn` forms

`design.tex` presents `commit_effects` with `exec fn` syntax. The framework
provides both: the original `proof fn commit_effects` for the ghost model, and
`exec fn commit_effects_concurrent` which applies writes to a `CommitStore`
(runtime) and advances per-object ghost write permits (verified) in a single call.
The worker calls `commit_effects_concurrent` after executing the task body,
matching the paper's intended exec-level API.

### Lifting lemma simplicity

`design.tex` claims the abstraction function is "a direct projection, since
the committed version map is the ghost state itself, requiring no extra
computation." This is accurate — see the explicit theorem statements in
section 2 ("Formal theorem statements"). The abstraction is:

```
α(s) = ExecutionState { object_versions: s.head, executed_tasks: s.completed_tasks }
```

The lifting lemma is pointwise: per-object version equality plus
`completed_tasks` match implies global state equality. The inductive lemma
(`lemma_inductive_n_tasks`) closes the loop by showing that applying
`advance_head` at each step produces the sequential execution's version,
so `per_object_version_correct` holds for N-task traces. No hidden
complexity.
