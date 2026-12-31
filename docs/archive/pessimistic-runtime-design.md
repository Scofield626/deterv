# Pessimistic runtime design

> Historical design or plan.
> See the [design book](../design.md) and [current trust boundary](../verus-tcb.md) for the current design and proof scope.

Deterministic concurrent execution runtime verified in Verus.

This document describes an earlier design for the [pessimistic runtime](../../verified/pes/).
For the framework-level design, see [the design guide](../design.md). For the
authority-transfer substrate used by pessimistic execution, see
[pessimistic-authority-cell-design.md](pessimistic-authority-cell-design.md).

## 1. Purpose

`verified/pes` is the concrete pessimistic runtime that instantiates the shared
deterministic-execution framework with:

- OS threads via a fixed-size thread pool
- blocking one-shot signals instead of async/await
- per-object verified commit authority
- per-slot verified authority transfer between predecessor and successor tasks

The point is not to verify `std::thread`, `DashMap`, or `Mutex`/`Condvar`
internals. The point is to make the runtime structure explicit enough that the
verified ghost protocol and the concrete exec lifecycle line up at a small,
auditable trust boundary.

## 2. Layering

The runtime has three layers.

### Framework core

`framework/*` provides the mechanism-agnostic pieces:

- the spec-level target state and refinement theorem
- `WritePermit` / `WritePermitList`
- `ObjInvariant`
- `commit_one` and `commit_effects`

This layer says what it means for concurrent commits to refine the sequential
reference order. It does not prescribe how a runtime decides when a task is
allowed to commit.

### Pessimistic authority-transfer layer

`verified/pes/authority_protocol.rs` and
`verified/pes/authority_cell.rs` implement the runtime-specific substrate that
moves the exact `WritePermit` from one writer to the next.

Key points:

- one protocol instance per `(obj, seq)` slot
- lifecycle `Pending -> Ready(WritePermit) -> Taken`
- one-shot publish/take discipline enforced by SM tokens
- initial-version permits are pre-published into cells at init time
- worker-side acquisition uses `wait_and_take` for every slot, including
  initial versions

This is the part that makes the current pessimistic runtime materially
different from the older "wait, then trustedly reconstruct the permit bundle"
shape.

### Exec substrate

The remaining runtime modules provide the concrete execution shell:

| Module | Role |
|--------|------|
| `task.rs` | coordinator + worker orchestration |
| `vdc/` | concrete dependency-slot table and registration contracts |
| `state.rs` | per-object invariants and initial permit creation |
| `signal.rs` | trusted blocking one-shot primitive |
| `verified/pool.rs` | trusted thread-pool wrapper |
| `store.rs` | trusted store wrapper |

This layer is intentionally small and explicit about trust.

## 3. Task Lifecycle

Every task follows the same high-level sequence.

```text
Coordinator                                   Worker
-----------                                   ------
allocate task id
register task slots in VDC
obtain:
  - prior_cells + take_caps
  - next_cells  + publish_caps
submit closure to pool  ------------------>  wait_and_take prior permits
                                             remove spent prior slots
                                             run body with read-only store
                                             commit_effects
                                             publish advanced permits
                                             return result
```

### Registration

Registration computes the task's per-object slots and returns a
`ExecHandleBundle` containing:

- `prior_cells`
- `next_cells`
- `prior_take_caps`
- `next_publish_caps`

The important invariant is that each cap sequence is aligned with the returned
cell sequence by SM instance ID. That gives the worker an exact authority path
for both acquisition and publication.

### Acquisition

For each prior cell, the worker calls `wait_and_take` and receives the unique
`WritePermit` for that `(obj, seq)` slot. There is no special-case path for
initial writers; `(obj, INITIAL_VERSION)` cells were already populated during
runtime setup.

### Commit

Once the worker has assembled the `WritePermitList`, it calls
`commit_effects`, which:

- applies the concrete writes to the trusted store
- advances each per-object ghost authority through its `ObjInvariant`

This is the shared mechanism-agnostic boundary from the framework layer.

### Publication

After commit, the returned advanced permits are published into successor cells
with the matching `publish_cap`s. Successor tasks then acquire those permits via
their own `wait_and_take` calls.

## 4. Runtime State

Two tracked state objects matter at the coordinator boundary.

### `ConcurrentRtState`

`ConcurrentRtState` stores the shared per-object invariants used by
`commit_effects`. It no longer stores a separate write-permit pool.
Initial permits are created at setup time and immediately moved into authority
cells.

### `TrustedVdcState`

`TrustedVdcState` carries the logical registration view used by the VDC
contracts. The concrete `DashMap` remains trusted, but the verified contracts
state how registration changes the logical per-object view.

## 5. Trust Model

The current trust split is deliberate.

| Component | Status | Why |
|-----------|--------|-----|
| Framework refinement and per-object commit rules | verified | core determinism argument |
| `AuthorityProtocol` SM | verified | phase and one-shot handoff invariants |
| `AuthorityCell` constructor and slot identity | verified | links each cell to a concrete SM instance |
| `publish_permit` / `wait_and_take` | trusted bridge | `WritePermit` is ghost-only; relies on concrete wakeup ordering |
| `TrustedNotify` | trusted substrate | `Mutex` + `Condvar` |
| `TrustedVdc` | trusted substrate | `DashMap` bookkeeping |
| `TrustedPool` / `StoreHandle` | trusted substrate | worker scheduling and external store effects |
| user task body | orthogonal exec code | opaque to the proof |

This is a narrower trust boundary than the older runtime shape. The protocol
facts about who may publish or take authority are machine-checked; the
remaining trust is concentrated in concrete runtime primitives.

## 6. Relationship to Other Docs

- [the design guide](../design.md) is the best starting point for the overall
  framework and refinement story.
- `concurrent-commit-effects-design.md`
  explains the shared store-integrated commit boundary.
- [pessimistic-authority-cell-design.md](pessimistic-authority-cell-design.md)
  explains why the authority-cell substrate exists and what it guarantees.
- [verus-tcb.md](../verus-tcb.md) is the exact trust inventory.

## 7. Verification and Testing

The intended branch-level checks for this runtime are:

```bash
./scripts/verus-check.sh
cargo test
```

Run both after changing runtime logic or its proof-carrying documentation.
