# Integrating `commit_effects_concurrent` into `verified_rt`

> **Superseded (2026-03-24).** Integration is complete and the sequential
> path (`VerifiedRtState`, `advance_for_spawn`) has been removed.
> `spawn_task_verified_concurrent` is now the only spawn path.

Date: 2026-03-18

## Problem

`verified_rt` has a working exec runtime (pool, VDC, signals) and a
sequential ghost model (`VerifiedRtState.advance_for_spawn`). The new
concurrent `commit_effects_concurrent` API is verified and refines
`advance_head`, but is disconnected from `verified_rt`.

The gap: `run_registered_task` (`task.rs:37`) has **no ghost state** —
it can't call `commit_effects_concurrent`. The ghost commit happens at
spawn time in the coordinator, not at execution time in the worker.

## Goal

Workers call `commit_effects_concurrent` after executing the task body.
The coordinator distributes per-object fragments at spawn time instead of
calling `advance_for_spawn`. The exec runtime (pool, VDC, signals) stays
unchanged.

## Key Insight: Zero Runtime Cost

All ghost state (`Tracked<>`, `WriteFrag`, `ObjInvariant`) is erased at
runtime. The pool closure's runtime behavior is identical to today. The
integration is purely in the proof structure — the exec code path doesn't
change.

```
Current closure (runtime):        Target closure (runtime):
  move || {                         move || {
    wait(prior_handles);              wait(prior_handles);
    vdc.remove_prior(...);            vdc.remove_prior(...);
    body();                           body();
    signal(next_handles);             signal(next_handles);
  }                                 }
  // identical at runtime — ghost state is erased
```

## Architecture

```
COORDINATOR (sequential)            WORKER (concurrent)
────────────────────────            ─────────────────────
For each task:                      On pool thread:
  1. vdc.register_handles()           5. wait_on_prior_handles()
  2. extract WriteFrag per obj        6. body()
  3. pool.submit(closure with         7. commit_effects_concurrent()
       exec_bundle + Tracked(frags))     (per-object invariant opens)
  4. update coordinator frag pool     8. signal(next_handles)
                                      9. return advanced frags
                                         (trusted transfer)
```

## Changes Required

### 1. Initialization: Create per-object invariants

**Where:** New companion to `TrustedVdc::init_rt_state` (`state.rs`)

For each object in `init_head`, call `init_obj_invariant` to create
`(ObjInvariant, WriteFrag)` pairs. Store invariants in a shared tracked
container. Initial fragments form the coordinator's fragment pool.

```rust
/// Create per-object invariants alongside VerifiedRtState.
pub proof fn init_concurrent_state(
    init_head: Map<ObjId, SeqNum>,
) -> (tracked result: ConcurrentRtState)
    requires
        forall|obj| init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
    ensures
        // one invariant + fragment per object, all at INITIAL_VERSION
```

New type (minimal):

```rust
pub tracked struct ConcurrentRtState {
    pub tracked invariants: Map<ObjId, ObjInvariant>,  // shared, never consumed
    pub tracked frag_pool: Map<ObjId, WriteFrag>,      // coordinator's pool
}
```

### 2. Spawn: Distribute fragments (replaces advance_for_spawn)

**Where:** New `register_task_concurrent` in `task.rs`

Instead of `advance_for_spawn` (which advances `rt_state.head`), the
coordinator extracts fragments for this task's write set from the pool.

```rust
fn register_task_concurrent(
    vdc: &TrustedVdc,
    task_spec: &TaskSpec,
    task_id: TaskId,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
) -> (result: (VerifiedRtExecHandleBundle, WriteFragList, Tracked<Seq<ObjInvariant>>))
    // pre: frag_pool has entries for all written objects
    // post: fragments extracted from pool, invariants cloned for this task
```

The coordinator's fragment pool is depleted for each spawned task.
The coordinator does NOT advance head — that happens at worker commit time.

**Critical detail:** The coordinator can't give T2 a fragment for object A
if T1 hasn't committed yet (T1 holds the current fragment). Two approaches:

- **Eager distribution:** Coordinator pre-creates fragments for ALL versions
  at init time (one per task in the reference schedule). Works for
  pessimistic scheduling where the full schedule is known.
- **Lazy transfer via signals:** T1 commits → advanced fragment goes into a
  trusted handoff → T2 receives it after wait. This is the general case.

For verified_rt (pessimistic), the lazy approach via signals is correct
because tasks wait on predecessors before committing.

### 3. Worker: Call commit_effects_concurrent

**Where:** New `run_registered_task_concurrent` in `task.rs`

```rust
fn run_registered_task_concurrent<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    vdc: Arc<TrustedVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: VerifiedRtExecHandleBundle,
    frags: WriteFragList,                        // len: usize (exec), frags: erased
    Tracked(invariants): Tracked<Seq<ObjInvariant>>,  // fully erased
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
        frags.wf(),
        frags.no_overflow(),
        write_frags_match_invariants(invariants, frags),
{
    let VerifiedRtExecHandleBundle { prior_handles, next_handles } = exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    if prior_handles.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }
    let value = invoke_task_body(body);

    // Ghost commit — erased at runtime.
    // Creates OpenInvariantCredits, opens per-object invariants,
    // does agree+update for each written object.
    let _advanced = commit_effects_concurrent(Tracked(invariants), frags);

    notify_successors_untyped(&next_handles);
    value
}
```

At runtime, `commit_effects_concurrent` is a no-op (all tracked data and
`OpenInvariantCredit` creation are erased). The worker does exactly the
same exec work as today.

### 4. Spawn: Submit closure with ghost state

**Where:** New `spawn_task_verified_concurrent` in `task.rs`

```rust
pub fn spawn_task_verified_concurrent<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    pool: &TrustedPool,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
    body: F,
) -> (result: PoolHandle<T>)
{
    let (exec_bundle, frags, Tracked(invariants)) =
        register_task_concurrent(&vdc, &task_spec, task_id, Tracked(conc_state));
    let obj_versions = task_spec.into_vec();

    pool.submit(move || run_registered_task_concurrent(
        vdc,
        obj_versions,
        exec_bundle,
        frags,               // runtime: just usize (len field)
        Tracked(invariants),  // runtime: erased (zero-sized)
        body,
    ))
}
```

The closure captures:

- `vdc: Arc<TrustedVdc>` — same as today
- `obj_versions: Vec<(ObjId, SeqNum)>` — same as today
- `exec_bundle: VerifiedRtExecHandleBundle` — same as today
- `frags: WriteFragList` — NEW: adds one `usize` to closure (len field)
- `Tracked(invariants)` — NEW: zero-sized (erased)
- `body: F` — same as today

Runtime cost of the change: **one extra `usize` per closure**. Ghost state
is free.

### 5. Fragment Transfer via Signals (Trusted)

After a worker commits, its advanced fragments need to reach successor
tasks. Since the signal mechanism (`TrustedNotify`) carries no payload,
we use a trusted adapter:

```rust
/// Trusted: after wait returns, the predecessor committed and the
/// fragment at the new version is available.
#[verifier::external_body]
pub proof fn receive_predecessor_frags(
    obj: ObjId,
    expected_version: SeqNum,
) -> (tracked frag: WriteFrag)
    ensures
        frag.wf(),
        frag.obj == obj,
        frag.version() == expected_version,
```

This is the existing trust pattern — the signal substrate guarantees
that after `wait` returns, the predecessor has committed. The fragment
transfer is the ghost-level analog of that guarantee.

Future improvement: model the signal as `AtomicInvariant<Option<WriteFrag>>`
and use `tracked_unwrap` to verify the transfer (PoWER's `OpPerm` pattern).

## What Changes in VerifiedRtState

Two options:

**Option A (recommended): Keep VerifiedRtState, add ConcurrentRtState alongside**

`VerifiedRtState` stays for VDC registration tracking (`registered`,
`allocated_task_ids`). `ConcurrentRtState` manages invariants and
fragments. The `head` field in `VerifiedRtState` becomes derived — it's
the spec-level reconstruction of "what per-object invariants collectively
represent." `advance_for_spawn` is no longer called.

This is incremental: the existing sequential proofs still work for
VDC registration. The concurrent proof is additive.

**Option B: Replace VerifiedRtState.head entirely**

Remove `head: Map<ObjId, SeqNum>` from `VerifiedRtState`. Per-object
invariants ARE the head. `completed_tasks` tracked via linear permit
consumption. `SignalFactCtx` adapted to source committed facts from
per-object invariants instead of monolithic head.

This is cleaner but higher risk — it touches `signal_facts.rs`,
`lifecycle.rs`, and VDC registration proofs.

## What Stays Unchanged

| Component | Why unchanged |
|-----------|---------------|
| `TrustedPool`, `PoolHandle` | Pool closure constraints trivially met |
| `TrustedVdc`, `register_handles_primitive` | Exec-level slot/handle creation unchanged |
| `TrustedNotify`, `wait`/`signal` | Exec-level blocking unchanged |
| `vdc.remove_prior` | Exec-level DashMap cleanup unchanged |
| `framework/boundary.rs` | Sequential `commit_effects` stays as spec reference |
| `framework/concurrent_boundary.rs` | `commit_one`, `commit_effects_concurrent` used as-is |
| `framework/concurrent_refinement.rs` | Refinement lemma used as-is |

## Implementation Steps

1. **Add `ConcurrentRtState`** — new tracked struct in `verified_rt/state.rs`
   with per-object invariants and fragment pool. Init function creates
   matched `(ObjInvariant, WriteFrag)` pairs. (~50 lines)

1. **Add `register_task_concurrent`** — extracts fragments for a task's
   write set from the pool. Creates `WriteFragList` + `Seq<ObjInvariant>`
   for the worker. (~40 lines)

1. **Add `run_registered_task_concurrent`** — worker function that calls
   `commit_effects_concurrent` after the body. (~30 lines, shown above)

1. **Add `spawn_task_verified_concurrent`** — public API that combines
   registration + pool submission with ghost state. (~30 lines, shown above)

1. **Add trusted fragment transfer** — `external_body` proof fn in
   `signal.rs` for successor fragment handoff. (~15 lines)

1. **Verify** — `scripts/verus-check.sh` must pass with the new code.

**Estimated total: ~165 new lines, 0 lines modified in existing code.**

The new functions are additive — the existing `spawn_task_verified` and
`run_registered_task` stay and continue to work.

## Risks

1. **Tracked closure capture:** Verus may have issues with `Tracked<Seq<T>>`
   in `FnOnce() + Send + 'static` closures. Mitigation: test early with
   a minimal closure capturing `Tracked(...)`.

1. **Fragment pool depletion order:** The coordinator must extract fragments
   in the right order (matching the reference schedule). For pessimistic
   scheduling this is natural since tasks are spawned in reference order.

1. **Invariant namespace collisions:** Per-object invariants need distinct
   namespaces. Use `obj.value` as the namespace (ObjId is u64).
