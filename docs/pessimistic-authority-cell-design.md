# Verified Authority Cells for Pessimistic Runtimes

Date: 2026-04-10

Status as of 2026-04-16 (branch `verified-permit-pass-tsm`, Phase 5 complete):

- The target design described in this document is **fully implemented**.
- `AuthorityCell` is a verified struct backed by the `AuthorityProtocol`
  tokenized state machine (`authority_protocol.rs`).
- `PublishCap` / `TakeCap` one-shot tokens are SM-generated linear tokens;
  their one-shot discipline is enforced by the SM, not by surrounding protocol.
- The `Pending → Ready(WritePermit) → Taken` cell lifecycle is encoded in the
  SM phase invariant.
- Zero `assume(false)` remain in `authority_cell.rs`.
- Initial-version authority is pre-published at init time via
  `TrustedVdc::pre_publish_initial_cells`; all acquisition paths (initial and
  non-initial) go through `wait_and_take`.
- Residual trust: `publish_permit` and `wait_and_take` are `external_body`
  because `WritePermit` has no exec representation; the blocking ordering
  guarantee still comes from `TrustedNotify` (Mutex+Condvar).
- See `docs/verus-tcb.md` for the full trust inventory.

## 1. Motivation

The current `verified_rt` commit path already has the right mechanism-agnostic
core:

- per-object authority is represented by `WritePermit`
- a task crosses the shared effects boundary via `commit_effects_concurrent`
- the postcondition returns the same authority advanced by one version

That core lives in:

- `framework/concurrent_ghost.rs`
- `framework/concurrent_boundary.rs`

The remaining awkward part is permit transport in the pessimistic runtime.
Today, `verified_rt/task.rs` still relies on trusted task-level shells to:

1. construct the task-local `WritePermit` bundle after predecessor waits
1. hand the advanced `WritePermitList` to successor tasks after commit

This is better than the older "synthesize permit from expected version" shape,
but it still trusts the runtime to move ghost authority correctly between tasks.

That trust boundary is too high-level for two reasons:

- it makes the active protocol less explicit than it should be
- it does not package a reusable substrate for other pessimistic runtimes

As a systems project, we want a smaller and more reusable abstraction: trust
the blocking substrate, not the permit-passing protocol step.

## 2. Problem Statement

For pessimistic `schedule-execute` runtimes, each writable `(obj, seq)` has a
single correct owner at any moment:

- initially: the runtime pool owns the initial authority
- before a task commits: the task owns the authority for its write set
- after the task commits: the advanced authority must live somewhere until the
  next writer acquires it

In the current `verified_rt` design, that "somewhere" is not represented as an
explicit verified state machine. Instead, the runtime:

- waits on predecessor signal slots
- trustedly materializes the task-local bundle
- commits
- trustedly forwards the advanced bundle to successor slots

The issue is not that this is logically wrong. The issue is that the ownership
transfer is not itself the verified abstraction. The runtime refinement story
still depends on trusted task-level bundle assembly.

## 3. Design Goals

We want a design that:

- keeps `commit_effects_concurrent` unchanged as the shared effects boundary
- verifies authority transfer between tasks instead of trusting task-level
  shells
- is reusable across pessimistic runtime designs, not only the current VDC
  worker pipeline
- keeps tracked proof transport internal and out of user-facing APIs
- does not introduce a second semantically independent lifecycle story

## 4. Non-Goals

This design does not:

- replace the mechanism-agnostic framework boundary
- make `WritePermit` a public runtime API for ordinary deterv users
- unify pessimistic and optimistic transport under one concrete runtime
  primitive
- verify `Mutex`, `Condvar`, thread pools, or other native runtime internals

The aim is narrower: reduce trust in pessimistic authority movement by giving
that movement a verified substrate.

## 5. Key Idea

The dependency-resolution slot should own the authority state.

More concretely: for pessimistic runtimes, readiness and write authority should
be the same protocol object. A successor should not get a permit because a
trusted helper reconstructs it after a wait. It should get the permit by taking
the exact `WritePermit` out of the slot it waited on.

This turns:

- "predecessor notifies successor"

into:

- "predecessor publishes the advanced authority into the successor slot"
- "successor waits until that slot is ready and then consumes the authority"

In the target design, the trusted boundary shrinks to the concrete
parking/wakeup substrate, while the ghost ownership transfer itself becomes
verified.

## 6. Proposed Abstraction

### 6.1 `AuthorityCell`

Introduce a reusable pessimistic substrate for one object/version authority
handoff.

Conceptually:

```rust
pub struct AuthorityCell {
    // concrete readiness / wakeup substrate
    // ghost invariant describing the logical owner
}

pub tracked struct PublishCap;
pub tracked struct TakeCap;
```

Each cell corresponds to one logical authority location for one `(obj, seq)`.

Logical cell state:

- `Pending`
- `Ready(WritePermit)`
- `Taken`

The key invariant is:

- if the cell is `Ready(p)`, then `p.wf()`
- `p.obj` is the cell's object
- `p.version()` is the cell's version
- there is at most one live owner among:
  - producer task local state
  - cell payload
  - consumer task local state

`Pending` means the producer has not deposited the authority yet.
`Ready` means the cell currently owns it.
`Taken` means the consumer already acquired it.

The `PublishCap`/`TakeCap` split makes the one-shot ownership discipline
explicit and prevents "publish twice" or "take twice" from being hidden inside
the implementation.

### 6.2 Core Operations

The reusable API should be small:

```rust
fn new_pending(obj: ObjId, seq: SeqNum)
    -> (cell: Arc<AuthorityCell>, Tracked(pub_cap): PublishCap, Tracked(take_cap): TakeCap)

fn new_ready(
    obj: ObjId,
    seq: SeqNum,
    Tracked(permit): Tracked<WritePermit>,
) -> (cell: Arc<AuthorityCell>, Tracked(take_cap): TakeCap)

fn publish(
    cell: &AuthorityCell,
    Tracked(pub_cap): Tracked<PublishCap>,
    Tracked(permit): Tracked<WritePermit>,
)

fn try_take(
    cell: &AuthorityCell,
    Tracked(take_cap): Tracked<TakeCap>,
) -> Option<Tracked<WritePermit>>

fn wait_and_take(
    cell: &AuthorityCell,
    Tracked(take_cap): Tracked<TakeCap>,
) -> Tracked<WritePermit>
```

`try_take` and `wait_and_take` are both useful:

- scheduler-driven pessimistic runtimes may prefer polling / readiness tests
- worker-blocking runtimes may prefer a direct blocking `wait_and_take`

The abstraction should support both without changing the ghost protocol.

## 7. Task-Level Packaging

`AuthorityCell` is the reusable per-slot building block. A task still needs a
normalized way to acquire and publish a full bundle.

Add a task-local packaging layer:

```rust
pub struct TaskAuthorityPlan {
    pub prior_cells: Vec<Arc<AuthorityCell>>,
    pub next_cells: Vec<Arc<AuthorityCell>>,
}
```

with two internal operations:

```rust
proof fn acquire_task_write_permits(...)
    -> Seq<WritePermit>

fn publish_task_write_permits(
    plan: &TaskAuthorityPlan,
    advanced: WritePermitList,
)
```

The important point is that these helpers would no longer be trusted
"construct/forward the right permits somehow" adapters. They would be thin
wrappers around verified cell operations.

## 8. Initial Authority

The current runtime treats initial-version writes specially by pulling them from
`ConcurrentRtState.write_permit_pool`.

The cleaner long-term design is to unify initial and non-initial acquisition:

- `(obj, INITIAL_VERSION)` starts in a `Ready(initial_permit)` cell
- every task, initial or non-initial, acquires authority from cells

This removes the current split between:

- initial permits from the coordinator pool
- non-initial permits from predecessor resolution

and leaves only one story: task authority comes from authority cells.

If the initial pool remains useful for bootstrapping or storage layout, that is
still fine, but the runtime-facing acquisition model should be cell-based.

## 9. Why This Generalizes Across Pessimistic Runtimes

The important generalization target is the protocol, not the exact data
structure.

All pessimistic designs share the same authority lifecycle:

1. authority becomes ready for a task
1. the task acquires the exact `WritePermitList` it is allowed to commit
1. the task crosses `commit_effects_concurrent`
1. the advanced authority is published for future writers

Different pessimistic runtimes differ in:

- how they compute dependencies
- how they store / index readiness objects
- whether workers block directly or a scheduler dispatches only ready tasks
- whether authority is tracked per edge, per object, or via a coarser grouping

Those differences should remain runtime-specific. The reusable piece is the
verified authority-transfer substrate that preserves unique ownership and
alignment with `(obj, seq)`.

For example:

- current `verified_rt`: one cell per `(obj, seq)` slot, naturally aligned with
  VDC handles
- centralized scheduler runtime: scheduler polls cells and only dispatches
  tasks whose required cells are all ready
- lock-based pessimistic runtime: the lock table may drive readiness, but the
  same authority-cell protocol can still model who owns the next valid permit

## 10. Relationship to Optimistic Designs

This proposal is intentionally pessimistic-specific.

Optimistic `execute-validate-commit` runtimes do not naturally move authority by
waiting on predecessor slots. They execute speculatively, validate, and only
then become ready to cross the commit boundary.

So `AuthorityCell` should not be treated as the universal runtime abstraction
for all backends.

The correct split is:

- shared framework abstraction:
  `WritePermit` / `WritePermitList` + `commit_effects_concurrent`
- pessimistic reusable substrate:
  `AuthorityCell`
- optimistic reusable substrate:
  a different authority source, likely validator-owned

The modularity claim is therefore:

- one shared verified effects boundary for all runtimes
- one reusable pessimistic authority-transfer substrate for schedule-execute
  runtimes

## 11. Migration Plan

### Phase 1: Introduce the cell protocol

Add an internal pessimistic module containing:

- `AuthorityCell`
- `PublishCap`
- `TakeCap`
- the per-cell invariant and one-shot operations

Keep the trusted boundary narrow: only the concrete wakeup / parking substrate
should remain `external_body`.

### Phase 2: Integrate with `verified_rt`

Replace `TrustedNotify`-only task transport with `AuthorityCell`-backed slots.

Registration should return a normalized task authority plan rather than raw
"wait here / notify there" handles with separate trusted bundle movement.

### Phase 3: Remove task-level trusted transport

Delete the current trusted task-level permit materialization / successor
publication shells once they are replaced by verified cell operations.

At that point, the runtime no longer needs to trust "who got which permit" at
task granularity.

### Phase 4: Validate reuse with a second pessimistic backend

Before claiming the abstraction is broadly reusable, implement or sketch a
second pessimistic runtime organization against the same substrate:

- scheduler-driven ready-task dispatch, or
- a different dependency controller shape

If both backends can share `AuthorityCell`, then the abstraction is doing real
work rather than merely renaming `verified_rt` internals.

## 12. Trust Impact

This design does not try to verify native concurrency internals. It improves the
shape of the trust boundary.

Before:

- trust the blocking substrate
- trust task-level authority reconstruction and forwarding

After:

- trust the blocking substrate
- verify authority publication / acquisition as part of the cell protocol

That is the main value: the remaining trust is concentrated in concrete runtime
primitives, while the logical permit movement becomes part of the
machine-checked protocol.

## 13. Recommended Placement

Do not expose this as a public deterv user API.

The recommended layering is:

- `framework/*`: mechanism-agnostic commit semantics
- `pessimistic/*` or `verified_rt/substrate/*`: reusable authority-transfer
  substrate for pessimistic backends
- concrete runtime modules: scheduling, worker execution, dependency indexing

This keeps the public story simple while still giving backend authors a useful,
auditable building block.

## 14. Summary

The proposed abstraction is not "put ghost state into notify" in the narrow
sense. The more precise takeaway is:

- embody authority into the dependency-resolution cell
- make readiness and exact permit ownership part of one verified protocol
- keep `commit_effects_concurrent` as the shared, mechanism-agnostic effects
  boundary

If adopted, this would turn pessimistic permit movement from a runtime-specific
trusted shell into a reusable verified substrate.
