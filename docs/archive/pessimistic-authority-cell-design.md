# Verified Authority Cells for Pessimistic Runtimes

> Historical design or plan.
> See the [design book](../design.md) and [current trust boundary](../verus-tcb.md) for the current design and proof scope.

Date: 2026-04-10
Updated: 2026-04-16

## Paper-level description

Each object's write authority is represented by a linear ghost token — a write permit — carrying an object identifier, a sequence number, and an authority identifier.
The runtime maintains a per-object atomic invariant that binds the authority identifier to the current ground-truth sequence number through a ghost variable (GhostVar<SeqNum>).
The sole operation that advances this variable is commit_effects_concurrent, which atomically consumes a write permit at version v and yields one at version v + 1.

To transfer write authority between successive tasks without a trusted reconstruction step, each (object, version) slot is governed
by a one-shot state machine instance (AuthorityProtocol).
The SM holds a storage_option field for the permit and issues two linear capability tokens at creation: a publish capability and a take capability.
A predecessor task deposits its advanced permit into the successor slot via the SM's publish transition — consuming the publish capability — and notifies a blocking signal.
The successor blocks on that signal and withdraws the permit via the take transition — consuming the take capability.
The SM invariants, proven inductively, guarantee that the withdrawn permit carries the correct (object, version, authority identifier) matching the per-object invariant, so no trusted reconstruction is required at the task boundary.

## Status

This design is implemented in the current `verified_rt/` runtime.

- `AuthorityProtocol` (`verified_rt/authority_protocol.rs`) is a verified
  `tokenized_state_machine!` protocol.
- `AuthorityCell` (`verified_rt/authority_cell.rs`) is a verified wrapper that
  combines that protocol with a concrete `TrustedNotify` blocking primitive.
- The lifecycle `Pending -> Ready(WritePermit) -> Taken` is enforced by the SM,
  not by ad hoc proof code.
- Initial-version authority is pre-published into `(obj, INITIAL_VERSION)` cells
  during runtime setup, so initial and non-initial acquisition use the same
  `wait_and_take` path.
- The old `pending_take_caps` bookkeeping and the `assume(false)`-based cap
  fabrication holes are gone.

The remaining trust is intentional and concentrated in the exec substrate:
`TrustedNotify`, `TrustedVdc`, the pool/store wrappers, and the `external_body`
bridge points that move ghost-only `WritePermit` values through the concrete
runtime. See [verus-tcb.md](../verus-tcb.md) for the full inventory.

## 1. Why This Exists

The framework-level deterministic-execution story is already mechanism-agnostic:

- per-object authority is represented by `WritePermit`
- tasks cross the shared effects boundary through
  `commit_effects_concurrent`
- the postcondition returns the same authority advanced by one version

That part lives in:

- `framework/concurrent_ghost.rs`
- `framework/concurrent_boundary.rs`
- `framework/concurrent_refinement.rs`

What pessimistic runtimes still need is a verified way to move the exact
`WritePermit` from one writer to the next.

Without a dedicated substrate, a runtime ends up trusting some higher-level
story like:

1. wait on the predecessor's readiness object
1. reconstruct the permit bundle that ought to be available now
1. commit
1. forward the advanced bundle to successor tasks

That shape is logically plausible, but it trusts too much. The question is not
just whether a successor is "ready"; the question is whether it receives the
exact unique authority token that allows the next commit. For pessimistic
schedule-execute runtimes, readiness and write authority should be represented
by the same protocol object.

## 2. Core Idea

Each `(obj, seq)` slot owns both:

- the readiness state for the next writer
- the `WritePermit` authorizing that exact version transition

So the protocol is not:

- predecessor notifies successor

It is:

- predecessor publishes the advanced permit into the successor slot
- successor waits for that slot and takes the exact published permit

That is the key design decision. The runtime no longer needs a trusted helper
that "reconstructs what the permit should have been after waiting". The waited
slot is itself the unique logical owner of that permit while the slot is ready.

## 3. Protocol Model

`AuthorityProtocol` is one SM instance per `(obj, seq)` slot.

### State

- `slot: (ObjId, SeqNum)` identifies which transition the cell covers
- `auth_id: int` ties the slot to the matching per-object invariant authority
- `phase: int` encodes `Pending`, `Ready`, or `Taken`
- `authority: Option<WritePermit>` stores the actual permit while the slot is
  ready
- `publish_cap: Option<()>` and `take_cap: Option<()>` are the one-shot SM
  tokens

### State transitions

```text
Pending --publish(p)--> Ready --take()--> Taken
```

`publish(p)` requires:

- the slot is still pending
- `p.wf()`
- `p.obj == slot.0`
- `p.version() == slot.1`
- `p.auth_id == auth_id`

`take()` requires:

- the slot is ready
- the one-shot `take_cap` for this exact SM instance

### Invariants

The important invariants are:

- `publish_cap` exists iff the slot is still pending
- `take_cap` exists iff the slot has not yet been consumed
- `authority` exists iff the slot is in the ready phase
- whenever `authority` exists, the stored `WritePermit` is well formed and
  matches the slot's `(obj, seq, auth_id)`

Those invariants are what let the runtime trust only the blocking substrate and
the ghost/exec bridge, rather than trusting protocol facts like one-shot
linearity or slot/permit alignment.

## 4. `AuthorityCell`

`AuthorityCell` is the runtime-facing wrapper for one protocol instance.

Conceptually it contains:

- a `TrustedNotify` for concrete blocking and wakeup
- a tracked `AuthorityInstance`, which holds the SM instance and phase token

The public API is intentionally small:

```rust
pub fn new(
    obj: ObjId,
    seq_num: SeqNum,
    Ghost(auth_id): Ghost<int>,
) -> (
    AuthorityCell,
    Tracked<AuthorityProtocol::publish_cap>,
    Tracked<AuthorityProtocol::take_cap>,
)

pub fn publish_permit(
    &self,
    Tracked(publish_cap): Tracked<AuthorityProtocol::publish_cap>,
    Tracked(permit): Tracked<WritePermit>,
)

pub fn wait_and_take(
    &self,
    Tracked(take_cap): Tracked<AuthorityProtocol::take_cap>,
) -> Tracked<WritePermit>
```

The split is deliberate:

- the SM proves the linear one-shot facts and the slot/permit alignment facts
- `TrustedNotify` provides the exec-level blocking primitive
- the wrapper exposes exactly the operations the runtime needs, and nothing more

`publish_permit` and `wait_and_take` are still `external_body`, but for a much
smaller reason than before: `WritePermit` has no exec representation, so the
actual ghost handoff cannot be implemented as ordinary runtime code. What is no
longer trusted is the protocol discipline around that handoff.

## 5. Runtime Integration in `verified_rt`

The current runtime uses the cell protocol in three places.

### Registration

`TrustedVdc::register_handles_primitive` walks the task's `(obj, seq)` list once
and returns:

- `prior_cells`: one cell for each required prior slot
- `next_cells`: one cell for each successor slot
- `prior_take_caps`: the matching SM take tokens
- `next_publish_caps`: the matching SM publish tokens

The important property is structural: the returned token sequences are aligned
with the returned cell sequences by SM instance ID. That replaces the older
proof apparatus that tried to keep a parallel ghost map of pending take caps in
sync with the concrete dependency table.

### Worker acquisition

In `run_registered_task_concurrent`, the worker now acquires authority directly
from cells:

1. iterate `prior_cells` in task order
1. call `wait_and_take` with the corresponding `take_cap`
1. collect the returned `WritePermit`s into the exact `WritePermitList` passed
   to `commit_effects_concurrent`

There is no separate trusted reconstruction step. The collected permits are the
permits that were actually published into those slots.

### Successor publication

After `commit_effects_concurrent` returns the advanced permits, the worker walks
`next_cells` and calls `publish_permit` with the matching `publish_cap` and the
advanced per-object permit.

So the runtime-level lifecycle is now:

```text
wait_and_take -> commit_effects_concurrent -> publish_permit
```

That is the concrete manifestation of the SM lifecycle.

## 6. Initial-Version Authority

The runtime no longer has one acquisition story for initial writes and another
for non-initial writes.

At setup time:

1. `TrustedVdc::init_concurrent_state` creates the per-object invariants and the
   initial `WritePermit`s
1. `TrustedVdc::pre_publish_initial_cells` creates one
   `(obj, INITIAL_VERSION)` cell per object
1. each initial permit is immediately published into that cell

After that, every task uses the same authority-acquisition path:

- look up the relevant prior cells
- call `wait_and_take`
- commit
- publish the advanced permit to the next cells

This unification matters because it removes a special case from both the proof
story and the runtime story. "Where task authority comes from" now has exactly
one answer: it comes from authority cells.

## 7. Trust Boundary

What is verified:

- the SM phase machine and its invariants
- one-shot token linearity for publish/take
- alignment between a ready slot and the stored `WritePermit`
- per-object commit correctness in `commit_effects_concurrent`
- the fact that initial and non-initial writes share the same ghost protocol

What remains trusted:

- `TrustedNotify`, because `Mutex`/`Condvar` blocking semantics are outside
  Verus
- `AuthorityCell::publish_permit` and `AuthorityCell::wait_and_take`, because
  they bridge ghost-only `WritePermit` values into the exec runtime
- `TrustedVdc`, because the concrete `DashMap` state is not reified as a fully
  verified concurrent map
- the pool/store wrappers and the user task body, which are orthogonal runtime
  trust boundaries

This is a better trust shape than the pre-TSM design. The remaining trust is in
concrete runtime substrate and ghost/exec boundaries, not in a protocol-level
story about who is allowed to publish or take authority.

## 8. Why This Is Reusable

The reusable part is the authority-transfer protocol, not the exact VDC data
structure.

All pessimistic runtimes share the same logical sequence:

1. a writer becomes eligible to own authority for `(obj, seq)`
1. that writer takes the exact permit for `(obj, seq)`
1. it crosses the shared commit boundary
1. it publishes the advanced permit for `(obj, seq + 1)`

Different runtimes may vary in:

- how they compute dependencies
- whether workers block directly or a scheduler dispatches only ready tasks
- how cells are indexed or grouped in concrete runtime state

But the protocol object that preserves unique ownership and exact slot/permit
alignment can stay the same.

This is also why the abstraction is intentionally pessimistic-specific.
Optimistic runtimes do not become ready by waiting on predecessor slots; they
validate snapshots and then cross the commit boundary. They should reuse the
shared framework boundary, not the pessimistic authority-cell substrate.

## 9. Remaining Open Work

Three items remain explicitly out of the "fully verified" set:

- `register_handles_primitive` still trusts the concrete `DashMap` bookkeeping
  that pairs cells with returned SM tokens
- `TrustedNotify` still supplies the wakeup ordering guarantee used by
  `wait_and_take`
- reuse across a second pessimistic backend has not yet been validated in code

These are real limitations, but they are narrower than the older design's
trusted permit-transport shell.

## 10. Summary

The key points are:

- readiness and exact write authority are represented by the same slot object
- the one-shot discipline is enforced by a verified state machine
- workers take the actual published permit, rather than reconstructing one
- initial and non-initial writes share the same acquisition path
- the shared framework boundary stays mechanism-agnostic, while pessimistic
  authority transfer gets its own reusable verified substrate

That is the architectural win of the authority-cell refactor.
