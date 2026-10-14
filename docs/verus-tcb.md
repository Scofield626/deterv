# Verified Runtime TCB Inventory

This file is the repo-specific trust inventory for the current Verus proof
surface. It lists every `external_body`, `assume_specification`, and
`uninterp spec` in the framework and verified runtimes, along with the exact
predicate each trusted item contributes, why it is still trusted, and which
verified call paths depend on it.

Scope notes:

- This inventory covers the current TSM-refactored `verified_rt/` design after
  the authority-cell rollout.
- `#[verifier::external_trait_specification]` items are not listed because the
  inventory focuses on `external_body`, `assume_specification`, and `uninterp spec`.
- User-supplied task bodies and `CommitStore` implementations remain trusted
  runtime code but are not part of this annotation inventory.

Final-value equality uses the [deterministic-task assumption](task-semantics.md#deterministic-task-assumption), no-bypass restriction, and faithful-storage assumptions.
The induction from these assumptions to final-value equality is a written argument, outside Verus.
The checked runtime theorem covers final versions and task completion.
For the pessimistic runtime, these assumptions introduce no new trusted annotations or verified task-body contracts.

## Summary of TSM-refactor trust changes

| Item | Before | After |
|---|---|---|
| `assume(false)` in `authority_cell.rs` | 2 | 0 |
| `materialize_issued_*` escape hatches | 2 | 0 |
| `pending_take_caps` ghost-map apparatus | ~600 LOC | deleted |
| `AuthorityCell` outer struct | `external_body` trusted shell | verified struct with SM instance |
| `AuthorityCell::new` | `external_body` constructor | verified constructor |
| Former coordinator permit pool | ghost permit pool | deleted; initial permits stay in coordinator-owned `VdcState` |

## Inventory

### `framework/store.rs`

- `StoreHandle<S, Mode>` (`external_body`)
  Trusted predicate: the wrapper stores one concrete `CommitStore` value plus a
  typestate marker, with no verified aliasing or ownership bugs introduced by
  the wrapper itself.
  Justification: the struct contains ordinary Rust fields and typestate
  `PhantomData`, but Verus does not inspect the concrete layout of this runtime
  wrapper.
  Downstream callers: all verified-runtime task orchestration and commit paths.

- `StoreHandle<S, ReadWrite>::new` (`external_body`)
  Trusted predicate: wraps a concrete `CommitStore` value in a `ReadWrite`
  handle.
  Justification: constructor for an opaque runtime wrapper.
  Downstream callers: runtime setup before `spawn_task`.

- `StoreHandle<S, ReadWrite>::id` (`uninterp spec`)
  Identifies the immutable handle, without exposing a mutable view of store contents.
  Application witnesses preserve this identity until release checks the intended store.

- `StoreHandle<S, ReadWrite>::apply` (`external_body`)
  Trusted predicate: applies concrete writes to the runtime store **and mints a
  `Tracked<StoreWitness<S::Value>>` (via `Tracked::assume_new` inside this
  trusted body) whose `store_map()` maps each written object to the supplied
  value**. This postcondition is the value-refinement trust boundary: the
  framework trusts the store to perform the write, and the witness is the
  proof-side reflection of that fact. Both application operations call storage before producing a witness.
  `commit_effects` cannot produce application evidence from version advancement alone.
  The value claim is stated only for keys occurring **once** in `writes`: an
  unconditional claim would be self-contradictory (hence unsound) for
  duplicate keys, and `writes` comes from an arbitrary user task body, so
  uniqueness cannot be required.
  Duplicated keys have no stored-value guarantee.
  The witness also records the handle identity, task ID, exact ordered write vector, and a historical snapshot of the borrowed input permits.
  This snapshot does not duplicate permit ownership.
  Application requires ownership of the declared permits and write authorization; the underlying `CommitStore` interface is unchanged.
  Justification: `CommitStore::store_apply` is an external runtime effect.
  Downstream callers: `framework/commit.rs::commit_effects`.

- `StoreWitness<V>` (`external_body` tracked struct) and its metadata accessors
  (`uninterp spec`)
  Trusted predicate: a ghost token attesting to store contents after a write;
  only minted by the trusted `apply` and `apply_versioned` operations.
  Downstream callers: `CommittedEffects::release`, pessimistic successor publication, and optimistic commit.
  These verified consumers require application evidence; a version-only contract is insufficient.

- `StoreHandle<S, Mode>::read` (`external_body`)
  Trusted predicate: returns the runtime store's current concrete value for one
  object.
  Justification: `CommitStore::store_read` is an external runtime effect.
  Downstream callers: framework helpers and runtime tests that read through a
  `ReadWrite` handle.

`TaskStore::read` is verified and checks declared access before using the trusted read above.
`reject_access` is a trusted, unconditionally panicking failure shell.
See [task semantics](task-semantics.md) for assumptions about access to shared store state, including through captured references.

### `framework/versioned_store.rs`

`VersionedCommitStore` adds single-version storage operations for optimistic epochs.
The existing `CommitStore` implementations used by other runtimes do not need these operations.
`StoreHandle<S, Versioned>` shares the ordinary handle representation; it adds no runtime allocation, map, or lock.
Its distinct mode prevents calling the ordinary application operation on a versioned handle.

- `new_versioned` (`external_body`) calls `reset_versions`, preserving values and setting every object to `INITIAL_VERSION`.
  It creates the private tracked `StoreVersions` token with the handle identity and an empty version map.
  Missing entries in this map denote `INITIAL_VERSION`.
- `observe` (`external_body`) calls `read_versioned` and records the returned object, version, and handle identity in a private `ReadObservation`.
  Storage must pair the returned value and version faithfully; that correspondence is a storage assumption, not a verified implementation theorem.
- `version` (`external_body`) requires the matching `StoreVersions` token and returns a concrete version equal to its ghost entry.
  The caller borrows the token, so versioned application cannot change it during validation.
- `apply_versioned` (`external_body`) calls `commit_versioned` with the exact ordered writes and distinct accessed objects.
  It advances the token's map and supplies a `StoreWitness` for the exact task, writes, and input permits.
  Its uniquely keyed value guarantee matches ordinary application.

The runtime's validation loop, access collection, object-permit advancement, and completion evidence remain verified.
The reference storage implementation and these storage contracts remain trusted.
The coordinator's execution order excludes overlapping reads and commits; the contracts do not promise general concurrent transactions.
Storage aliases must obey the same no-bypass restriction as ordinary storage.

### `verified_rt/pool.rs` and `shared/worker_pool.rs`

- `LocalFuture<T>` (`external_body`) and `predicate` (`uninterp spec`)
  Trusted predicate: owns one boxed future whose completed output satisfies the predicate.
  Justification: a concrete return type is needed for verified factory-closure postconditions.
  Downstream callers: joinable and detached worker factories.

- `LocalFuture::new` (`external_body`)
  Trusted predicate: any value satisfying the wrapper predicate equals the supplied future's output after completion.
  Justification: boxing and dynamic future polling are outside Verus.
  Downstream callers: factories wrapping `run_registered_task`.

- `TrustedPool` (`external_body`) and its implementation (`external`)
  Trusted predicate: owns worker threads and their shared input queue.
  Justification: the wrapper delegates thread creation, queue wakeups, and shutdown to `shared/worker_pool.rs`, included as an `external` module.
  Workers share the existing Crossbeam queue and each drives a Tokio `LocalSet`.
  The optimistic runtime reuses this implementation through its own submission and completion adapter.
  A Tokio notification wakes idle queue receivers; registration precedes the queue check to prevent lost wakeups.
  Closing the queue wakes all receivers, and awaiting each `LocalSet` drains its tasks.
  Factories cross threads with `Send`; futures remain on the thread that constructs them.
  This avoids [Verus issue #2323](https://github.com/verus-lang/verus/issues/2323) without disabling lifetime checks.
  Downstream callers: verified spawn paths and harness setup.

- `PoolHandle<T>` (`external_body`) and `predicate` (`uninterp spec`)
  Trusted predicate: owns the one-shot result receiver for one submitted task.
  Justification: wraps the existing bounded Crossbeam result channel.
  Downstream callers: task joins.

- `TrustedPool::submit` (`assume_specification`)
  Trusted predicate: requires the factory precondition and binds successful handle results to a future satisfying the factory postcondition.
  Each successful result must also satisfy that future's predicate.
  Justification: channel delivery, factory execution, future polling, and panic transport remain trusted.
  Downstream callers: `spawn_task`.

- `TrustedPool::submit_detached` (`assume_specification`)
  Trusted predicate: requires the factory precondition.
  It provides no completion evidence.
  Justification: the same queue and local-executor implementation as joinable submission.
  Downstream callers: detached runtime scheduling.

- `PoolHandle::join` (`assume_specification`)
  Trusted predicate: successful results satisfy the handle predicate; errors provide no completion evidence.
  Justification: consuming the result receiver returns a future's output at most once.
  Dropping a handle detaches its task rather than aborting it.
  Downstream callers: verified `TaskHandle` join methods.

- `block_on` (`external_body`)
  Trusted predicate: returns the supplied future's completed output.
  Justification: a coordinator-local Tokio runtime polls it to completion.
  Downstream callers: terminal-permit collection; workers never use this blocking adapter.

Explicit pool shutdown drains the queue and local tasks before joining worker threads.
It can wait indefinitely after a predecessor fails or abandons its permits.
Pool destruction without explicit shutdown does not promise completion.
The final theorem requires successful completion evidence and terminal permits; neither cancellation nor a failed join supplies them.
These are safety contracts for completed runs, not verified scheduling or recovery guarantees.

### `verified_rt/signal.rs`

- `TrustedNotify` (`external_body`)
  Trusted predicate: owns one concrete blocking one-shot signal.
  Justification: backed by `std::sync::Mutex` and `Condvar`.
  Downstream callers: none on the verified path (post-Option B,
  `AuthorityCell` uses `GhostOneShot`; retained for harness use).

- `TrustedNotify::slot` (`uninterp spec`)
  Trusted predicate: names the `(ObjId, SeqNum)` slot tracked by the signal.
  Justification: spec-only identifier for the opaque runtime object.
  Downstream callers: `TrustedNotify::new` and legacy harness callers.

- `TrustedNotify::new` (`external_body`)
  Trusted predicate: constructs a signal tagged with the requested slot.
  Justification: concrete `Mutex`/`Condvar` allocation is outside Verus.
  Downstream callers: legacy harness only.

- `TrustedNotify::wait` (`external_body`)
  Trusted predicate: blocks until the signal fires.
  Justification: concrete blocking semantics live in `std::sync`.
  Downstream callers: none on the verified path (retained for harness use).

- `TrustedNotify::notify_one` (`external_body`)
  Trusted predicate: wakes one waiter on the signal.
  Justification: concrete wakeup semantics live in `std::sync`.
  Downstream callers: none on the verified path (retained for harness use).

- `GhostOneShot<G>` (`external_body` struct) + `new`/`send`/`wait`
  (`external_body`)
  Trusted predicate: a one-shot cross-thread ghost channel with an acceptance
  predicate fixed at construction. `send` consumes a token satisfying the
  predicate and publishes one notification permit; `wait` awaits and consumes it before returning a token
  satisfying the predicate (`Tracked::assume_new` inside `wait` — **the single
  `assume_new` on the handoff path**). Content is constrained by the channel
  predicate; the trusted part is the cross-thread relay of the one linear
  token (Tokio notification delivery and consumption).
  Downstream callers: `AuthorityCell::{publish_permit, wait_and_take}`.

### `verified_rt/authority_cell.rs`

**Zero trust markers (post-Option B).** `AuthorityCell` is a verified struct
wrapping the SM `Instance` and a `GhostOneShot<phase>` channel;
`publish_permit` runs the verified `do_publish` (deposit into SM storage) and
relays the `Ready` phase token; async `wait_and_take` receives it and runs the
verified `do_take` (withdraw), with the returned permit's
`wf`/slot/version/`auth_id` **proven** from the SM invariants. The only trust
on the handoff path is `GhostOneShot::{send, wait}` above.

### `verified_rt/vdc/controller.rs`

`Vdc` and `VdcState` name the controller and its proof state without classifying the whole component as trusted.
Registration-history reasoning and permit handoff are verified; the concrete controller operations listed below retain their trusted contracts.
`register_initial_permissions` retains setup permissions in tracked state without creating notification entries.
Verified registration removes first-access permissions from that state exactly once; later accesses use predecessor cells.

- `Vdc` (`external_body`)
  Trusted predicate: owns the concrete dependency-controller runtime state —
  a `DashMap` plus atomic task-ID counter.
  Justification: the concrete concurrent map is outside Verus.
  Downstream callers: all verified-runtime registration and cleanup paths.

- `Vdc::id` (`uninterp spec`) is stable controller identity only.
  Evolving registered versions, allocated IDs, and harvest rights live in the
  opaque, exclusively owned `VdcState`, accessed through mutable borrows.

- `Vdc::new` (`external_body`) constructs an empty controller and its sole
  tracked history together. There is no repeatable `init_state` authority mint.

- `next_task_id_with_state` (`external_body`) returns an opaque, consumable,
  controller-bound ID. The atomic checked increment returns `None` at exhaustion
  and never wraps; the mutable history records successful allocations.

- `register_handles_primitive` (`external_body`) consumes the allocation token
  and borrows the open controller history immutably. It returns correctly routed
  cells and one-shot capabilities; checked registration updates versions and the
  reference log after this call. Unique history,
  aligned input versions, genesis authority IDs, and closed-state checks justify
  availability. Concrete DashMap bookkeeping remains trusted.

- `take_terminal_cell` (`external_body`) requires closed registration and consumes
  the object's unharvested right. It retrieves the matching terminal cell and
  take capability under the genesis authority. `wait_and_take` then obtains the
  actual permit through the verified handoff. Repeated harvest is rejected.

- `remove_prior` (`external_body`) requires borrowed ownership of permits matching
  each cell's object, version, and authority. Atomic `remove_if` also checks concrete
  cell identity, so cells from another controller cannot delete local slots.
  It does not change dispatcher history; concrete cleanup remains trusted.

### `verified_rt/state.rs`

`VdcState::finish` has no trusted body. It derives access counts from the
controller's private registration history and checks terminal ownership against
registered versions and authorities. Successful joins record completion tokens
in the same state, including for tasks with no access slots.

Both spawn variants record tasks in the controller's registration history.
Detached submission returns no handle or completion token to the caller, so it cannot by itself supply the completion evidence required by `finish`.
Callers supply input versions matching the controller's registered versions when spawning, and the final registered versions when harvesting terminal permits.

### `verified_rt/task.rs`

The worker verifies invocation of the task body against its closure precondition.
Task determinism remains a workload assumption, not a postcondition of invocation.

The worker constructs `TaskCompletion` after applying writes to shared store state and publishing successor permits.
The private completion module makes `publish_successor_cells` the sole constructor.
It consumes matching application evidence and returns completion containing only task and controller identities.

(`collect_authority_handles` is now verified — it is a recursive proof
function that clones task-local `Arc<ObjInvariant>` handles into positional
order. The prior `external_body` + `panic!` body is gone. No trust entry.)

### `verified_rt/store.rs`

- `InMemoryStore<V>` (`external_body` struct) and its `CommitStore` impl
  (plain Rust outside the `verus!` block)
  Trusted predicate: a DashMap-backed key/value store implementing the
  external `CommitStore` trait faithfully.
  Justification: concrete store implementations are user-provided runtime
  code by design; the framework's trust in them is centralized in
  `StoreHandle` (above).
  Downstream callers: the direct harness and benchmarks.

### Test and benchmark harnesses

`tests/support/runtime.rs` supplies shared setup.
Runtime tests live in `tests/verified_runtime/`; benchmarks live in `benches/`.

Most smoke/benchmark setup and scheduling helpers are `external_body` drivers.
Their dynamic `TaskSpec` validation checks shape; it is not a proof of every
spawn precondition. They are measurement scaffolding outside checked caller
reasoning. The exception is `run_refinement_chain` and its `run_refinement_e2e`
entry: allocation, spawning, joins, closure, harvest, and loop invariants are verified. Only
`e2e_pool_store` construction is trusted and it has no ghost postconditions.

The refinement loop is a verified integration test: it spawns tasks accessing both `x` and `y`, records their successful joins, and collects the final permits before calling `finish`.
It also includes a task with no accesses, whose completion must still be recorded.
The resulting agreement covers object versions and completed task IDs; equality of values in shared store state depends on the [task contract and semantic argument](task-semantics.md).
Benchmark drivers that use the same spawn implementation still need to establish the completion and final-permit evidence before applying `finish`.

## Open trust-reduction work

The logical controller history is now exclusively owned, but concrete DashMap routing and its correspondence to that history remain trusted.
Verifying those map operations, the `GhostOneShot` relay, and reads and writes to shared store state would reduce trust further.
The value induction remains a conditional semantic argument under the explicit task/store assumptions, outside mechanization.

## Verification evidence

The former VDC state contract admitted a contradiction, so verification against it cannot substantiate correctness claims.
Use the repaired contracts and regression probes; the later fuel hint alone does not show that every earlier obligation depended on the contradiction.
Controller identity binding also does not prove that separately constructed controllers have unequal ghost IDs: the foreign-state probe rejects an unproved match.
Value claims remain conditional on the assumptions and induction in [task semantics](task-semantics.md).

### `verified_optimistic_rt/mod.rs`

`run_epoch` is a blocking, single-epoch example that reuses `TrustedPool` and the framework's storage and permit operations.
Versioned storage has the explicit trusted contracts listed above.
Callback invocation is verified and requires each callback's precondition for each `ReadView` with an empty read set.
The private execution evidence connects the callback's postcondition to its complete read observations, ordered writes, result, and task identity.
The coordinator cannot change that evidence when it validates speculative output or replaces it with a retry.

`ReadView::get` records the version returned by storage with each value.
`validate_reads` compares every observation with a concrete storage version justified by the coordinator's `StoreVersions` token.
That token's ghost map agrees with the coordinator's current object permits.
`commit_versioned_effects` applies writes, advances concrete storage versions through the trusted storage boundary, and verifies permit advancement.
The runtime has no separate storage wrapper, concrete version map, or read/write lock.
The success contract exposes committed task completion and final-version equality with the committed transaction log.
Each committed execution's recorded read versions must match the input permits retained by its application evidence.
Every read is retained, including repeated and absent reads; validation cannot replace an earlier observation with a current version.
The coordinator rejects mismatched versions and retries the initial invocation once, including after read-only accesses.
A retry must pass the same validation before application.
Empty-access tasks have execution evidence even though they advance no object permits.
Completion also retains application evidence for each committed task's exact ordered writes and access set.

Callbacks must support execution at epoch start and during retries, read only through `ReadView::get`, and have no external effects or mutable store aliases.
Worker failures drain initial speculation before returning; retry errors leave the committed prefix, and storage panics have no rollback guarantee.
Final-value equality and eventual completion remain outside the checked theorem.
The [optimistic value argument](task-semantics.md#optimistic-epochs) states the additional semantic assumptions and induction.
As in the pessimistic runtime, the storage witness is local; the final-version theorem does not establish whole-store value equality.
