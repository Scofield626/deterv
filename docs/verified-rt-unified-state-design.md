# verified_rt Unified-State Design

> **Superseded (2026-03-24).** `VerifiedRtState` and `advance_for_spawn`
> have been removed. The concurrent path (`ConcurrentRtState` +
> `spawn_task_verified_concurrent`) is now the only spawn path.
> See [`concurrent-commit-effects-design.md`](concurrent-commit-effects-design.md).

Date: 2026-03-13

## Purpose

This document records the implemented unified-state refactor for `verified_rt/`.

The goal is to expose the ghost `commit_effects` consequences at the public
spawn boundary without requiring callers to manipulate the internal
proof-specific protocol state directly.

The implementation does not make `Permit` a public API object. Instead:

- the caller supplies a dependency specification through `TaskSpec`
- the caller threads a single tracked `VerifiedRtState`
- the public spawn API exposes the ghost `advance_head` and
  `completed_tasks.insert(task_id)` effects directly

That is the intended paper-facing effect: the runtime API now surfaces the
logical commit transition rather than hiding it behind internal proof plumbing.

## Implemented State Token

The unified tracked token is:

```rust
pub tracked struct VerifiedRtState {
    pub ghost registered: Map<ObjId, SeqNum>,
    pub ghost allocated_task_ids: Set<TaskId>,
    pub ghost head: Map<ObjId, SeqNum>,
    pub ghost completed_tasks: Set<TaskId>,
    pub tracked ctx: SignalFactCtx,
}
```

The caller-visible fields are exactly the ghost state that matters at the spawn
boundary:

- `registered`
  The registered version view used to check `TaskSpec`.
- `allocated_task_ids`
  The task-ID allocation history.
- `head`
  The public resolved-dependency frontier.
- `completed_tasks`
  The set of logically committed tasks.

The signal-fact machinery is no longer wrapped in a separate witness struct.
`SignalFactCtx` is stored directly in `VerifiedRtState` as the internal tracked
context that justifies the public ghost transition.

## Invariant Shape

`VerifiedRtState` exposes two open spec predicates:

- `ghost_inv()`
  The internal ghost consistency facts.
- `inv(vdc)`
  The full runtime invariant tying the tracked state back to `TrustedVdc`.

The internal invariant says:

- `ctx.head_tok` belongs to `ctx.inst`
- committed keys are sound with respect to the tokenized head
- `ctx.head_tok.value() == head`
- `registered >= head` on overlapping keys
- unregistered heads are pinned to `INITIAL_VERSION`
- every non-initial version up to `head[obj]` is present in `committed_keys`

The full invariant additionally states:

- `vdc.well_formed()`
- `vdc.registered_view() == registered`
- `vdc.allocated_task_ids() == allocated_task_ids`

This is enough for the spawn proof to talk only in terms of `registered`,
`head`, and `completed_tasks`, while `SignalFactCtx` discharges the internal
committed-fact obligations.

## Public API Surface

The public spawn entrypoints now take `Tracked<&mut VerifiedRtState>`:

```rust
pub fn spawn_task_verified<F, T>(
    pool: &TrustedPool,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(rt_state): Tracked<&mut VerifiedRtState>,
    body: F,
) -> (result: PoolHandle<T>)
```

The key public preconditions are:

- `old(rt_state).inv(&vdc)`
- `task_id` was allocated and is not already completed
- `task_spec` is well formed
- `task_spec` matches the registered view
- every written object already appears in `head` at least at its required
  first-occurrence version
- written registered versions are below `u64::MAX`

The key public postconditions are:

- `rt_state.inv(&vdc)`
- `rt_state.allocated_task_ids` is unchanged
- `rt_state.registered` matches the VDC registration update
- `rt_state.head == advance_head(old(rt_state).head, writes)`
- `rt_state.completed_tasks == old(rt_state).completed_tasks.insert(task_id)`

## Spawn Proof Architecture

The spawn path no longer goes through `simulate_verified_rt_worker`.

Instead, the ghost transition is performed directly by:

- `register_task_with_rt_state` in `verified_rt/task.rs`
- `VerifiedRtState::advance_for_spawn` in `verified_rt/state.rs`

The structure is:

1. Perform the concrete VDC registration with `register_handles_primitive`.
1. Construct the old and new dependency-state views directly:
   `dep_before` and `dep_after`.
1. Call `signal_fact_advance_head` to move the signal-fact head token to the
   post-registration `advance_head(...)` state.
1. Call `signal_fact_record_committed_obj_versions` to record the newly
   committed successor versions for the task's writes.
1. Update `registered`, `allocated_task_ids`, `head`, and `completed_tasks`
   directly.
1. Re-establish `ghost_inv()` and therefore `inv(vdc)`.

The central proof method is:

```rust
proof fn advance_for_spawn(
    tracked &mut self,
    vdc: &TrustedVdc,
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
)
```

This method is the direct ghost realization of the spawn-boundary logical
effect. It bypasses `DepController -> Permit -> simulate_verified_rt_worker`
on the spawn path entirely.

## Helper Lemmas

One small helper lemma remains in the VDC model:

- `lemma_registered_view_after_written_obj`

Its only purpose is to recover the concrete fact that, after verified-runtime
registration, a written object is present in the new registered map at the
successor version. This is needed because the proof consumes the VDC exec
postcondition directly rather than reconstructing the old simulation bridge.

## Semantic Note

The stronger spawn postconditions are ghost-state facts, not concrete
wall-clock completion guarantees.

`spawn_task_verified` still:

- registers concrete wait/signal handles
- submits a closure to the pool
- returns immediately

The tracked state reflects the verified sequential interpretation of the task,
not the claim that the worker thread has already finished.

## Non-Goals

This refactor does not:

- expose `Permit` as a public tracked parameter
- change the trusted runtime substrate
- change the worker runtime shape
- implement the optimistic execution/validation path

The change is specifically about state packaging and where the already-verified
ghost transition becomes visible.

## Future Work

The same packaging still applies to an optimistic validator:

- speculative execution would produce completed candidates
- a sequential validator would advance `VerifiedRtState.head`
- aborted tasks would leave the unified state unchanged

That would change the L1 protocol, but not the basic "single tracked runtime
state plus direct ghost transition" pattern.

## Trust Impact

No trust expansion is intended.

The trusted substrate remains:

- thread-pool execution
- blocking signals
- DashMap-backed slot table
- user task body opacity

This refactor only changes the public ghost API boundary.
