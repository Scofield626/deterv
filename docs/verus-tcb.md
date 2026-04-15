# Verified Runtime TCB Inventory

This file is the repo-specific trust inventory for the current Verus proof
surface. It lists every `external_body`, `assume_specification`, and `uninterp spec` in `framework/` and `verified_rt/`, along with the exact predicate each
trusted item contributes, why it is still trusted, and which verified call
paths depend on it.

Scope notes:

- This inventory covers the current checked-in proof boundary, not hypothetical
  future refactors.
- `#[verifier::external_trait_specification]` items are not listed below because
  Phase 4 asked specifically for `external_body`, `assume_specification`, and
  `uninterp spec`.
- User-supplied task bodies and `CommitStore` implementations remain trusted
  runtime code, but they are not part of this Verus annotation inventory.

## Phase 4 status

- Narrowed: the raw `StoreHandle<ReadWrite>` -> `StoreHandle<ReadOnly>` cast now
  lives in `framework/store.rs::StoreHandle::as_read_only`, instead of inside
  `verified_rt/task.rs`.
- Kept trusted: `verified_rt/vdc/vdc_exec.rs::register_handles_primitive`
  remains the bridge from concrete `DashMap` slot population to the logical
  `registered_view()` / `allocated_task_ids()` model, because those views are
  still represented by uninterpreted specs.
- Kept trusted: `verified_rt/task.rs::materialize_task_invariant_seq` still
  bridges a tracked `Map<ObjId, ObjInvariant>` to a tracked positional `Seq`;
  there is not yet a verified tracked projection pattern that removes this seam.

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
  Downstream callers: runtime setup before `spawn_task_verified_concurrent`.

- `StoreHandle<S, ReadWrite>::as_read_only` (`external_body`)
  Trusted predicate: reborrows a `ReadWrite` handle as the corresponding
  `ReadOnly` handle over the same underlying store.
  Justification: this is a typestate-only cast across `PhantomData` markers; the
  cast is layout-based Rust trust, not a Verus-proved coercion.
  Downstream callers: `verified_rt/task.rs::invoke_task_body_with_store`.

- `StoreHandle<S, ReadWrite>::apply` (`external_body`)
  Trusted predicate: applies concrete writes to the runtime store.
  Justification: `CommitStore::store_apply` is an external runtime effect.
  Downstream callers: `framework/concurrent_boundary.rs::commit_effects_concurrent`.

- `StoreHandle<S, ReadWrite>::read` (`external_body`)
  Trusted predicate: returns the runtime store's current concrete value for one
  object.
  Justification: `CommitStore::store_read` is an external runtime effect.
  Downstream callers: framework helpers and runtime tests that read through a
  `ReadWrite` handle.

- `StoreHandle<S, ReadOnly>::read` (`external_body`)
  Trusted predicate: returns the runtime store's current concrete value for one
  object without exposing `apply`.
  Justification: same trusted store read boundary as above, with a narrower
  API surface.
  Downstream callers: user task bodies executed through
  `verified_rt/task.rs::invoke_task_body_with_store`.

### `verified_rt/pool.rs`

- `TrustedPool` (`external_body`)
  Trusted predicate: owns a concrete worker pool and shared MPMC queue.
  Justification: implemented with `crossbeam-channel` and `std::thread`, which
  are outside Verus.
  Downstream callers: `spawn_task_verified_concurrent` and test harness setup.

- `PoolHandle<T>` (`external_body`)
  Trusted predicate: owns the one-shot result channel for one submitted task.
  Justification: wraps a concrete `crossbeam_channel::Receiver`.
  Downstream callers: task joins returned from `TrustedPool::submit`.

- `TrustedPool::submit` (`assume_specification`)
  Trusted predicate: enqueues one closure for execution and returns its join
  handle.
  Justification: channel send and worker scheduling are outside Verus.
  Downstream callers: `verified_rt/task.rs::spawn_task_verified_concurrent`.

- `TrustedPool::submit_detached` (`assume_specification`)
  Trusted predicate: enqueues one detached closure for execution.
  Justification: same worker-pool scheduling boundary as `submit`.
  Downstream callers: detached runtime scheduling paths.

- `PoolHandle<T>::join` (`assume_specification`)
  Trusted predicate: waits for the submitted closure result and returns either
  the value or a panic string.
  Justification: channel receive and panic transport are outside Verus.
  Downstream callers: user-facing task join path.

### `verified_rt/signal.rs`

- `TrustedNotify` (`external_body`)
  Trusted predicate: owns one concrete blocking one-shot signal.
  Justification: backed by `std::sync::Mutex` and `Condvar`.
  Downstream callers: `AuthorityCell`.

- `TrustedNotify::slot` (`uninterp spec`)
  Trusted predicate: names the `(ObjId, SeqNum)` slot tracked by the signal.
  Justification: spec-only identifier for the opaque runtime object.
  Downstream callers: `TrustedNotify::new`, `AuthorityCell::new`, and slot
  correspondence proofs.

- `TrustedNotify::new` (`external_body`)
  Trusted predicate: constructs a signal tagged with the requested slot.
  Justification: concrete `Mutex`/`Condvar` allocation is outside Verus.
  Downstream callers: `AuthorityCell::new`.

- `TrustedNotify::wait` (`external_body`)
  Trusted predicate: blocks until the signal fires.
  Justification: concrete blocking semantics live in `std::sync`.
  Downstream callers: `AuthorityCell::wait`.

- `TrustedNotify::notify_one` (`external_body`)
  Trusted predicate: wakes one waiter on the signal.
  Justification: concrete wakeup semantics live in `std::sync`.
  Downstream callers: `AuthorityCell::publish_permit`.

### `verified_rt/authority_cell.rs`

| Item | Before | After |
| --- | --- | --- |
| `AuthorityCell` | `external_body` trusted shell | removed; verified struct with `CellInvariant` |
| `AuthorityCell::slot` | uninterpreted spec identity | removed; derived from invariant constant |
| `AuthorityCell::new` | `external_body` constructor | removed; verified constructor |
| `AuthorityCell::take_waited_permit` | `external_body` permit fabricator | removed; verified extraction with one inline `assume(false)` |
| `AuthorityCell::publish_permit` | `external_body` deposit + notify | removed; verified invariant deposit plus trusted `notify_one()` |

- `AuthorityCell::wait` (`external_body`)
  Trusted predicate: blocks until the cell has been published.
  Justification: delegated directly to the trusted signal.
  Downstream callers: `wait_on_prior_cells_untyped`.

Residual inline trust note: `AuthorityCell` is now verified around a
cell-local `AtomicInvariant` carrying the `Pending -> Ready(WritePermit) -> Taken` payload. Two targeted `assume(false)` statements remain inside verified
code:

- `AuthorityCell::publish_permit` assumes the cell is still `Pending` when the
  matching `PublishCap` is consumed.
- `AuthorityCell::take_waited_permit` assumes the cell is `Ready` after
  `AuthorityCell::wait` returns.

These are no longer `external_body` or `uninterp spec` trust items, but they
are the remaining non-verified facts in the authority-cell handoff path.

Additional limitation note: `PublishCap` and `TakeCap` remain proof-fabricable
from their spec forms. Their one-shot use is not enforced by the token type
alone; it still depends on the surrounding VDC protocol and the cell-state
checks above.

Net reduction for Phase 5: 5 `external_body` items and 1 uninterpreted spec fn
removed from the authority-cell handoff path, replaced by 2 targeted inline
`assume(false)` statements with local justification.

### `verified_rt/vdc/vdc_exec.rs`

- `TrustedVdc` (`external_body`)
  Trusted predicate: owns the concrete dependency-controller runtime state,
  currently a `DashMap` plus debug bookkeeping.
  Justification: the concrete concurrent map is outside Verus.
  Downstream callers: all verified-runtime registration and cleanup paths.

- `TrustedVdc::new` (`external_body`)
  Trusted predicate: constructs an empty controller whose logical view is empty.
  Justification: concrete `DashMap` allocation is outside Verus.
  Downstream callers: runtime setup and tests.

- `TrustedVdc::registered_view` (`uninterp spec`)
  Trusted predicate: logical map from object IDs to their current registered
  version.
  Justification: there is not yet a verified concrete/ghost representation tying
  the `DashMap` contents to this logical view.
  Downstream callers: all VDC registration, state-matching, and task contracts.

- `TrustedVdc::allocated_task_ids` (`uninterp spec`)
  Trusted predicate: logical set of task IDs already allocated by the runtime.
  Justification: debug/runtime bookkeeping is not represented by verified state.
  Downstream callers: task-ID allocation and `state_matches`.

- `TrustedVdc::allocate_task_id` (`external_body`)
  Trusted predicate: returns a fresh task ID and advances the logical allocated
  set accordingly.
  Justification: backed by `AtomicU64` and optional debug state.
  Downstream callers: `spawn_task_verified_concurrent`.

- `TrustedVdc::get_or_create` (`external_body`)
  Trusted predicate: returns the unique `AuthorityCell` for one slot, creating it
  if absent, with the cell's derived `slot()` / `auth_id()` matching the
  requested slot metadata.
  Justification: wraps the raw `DashMap::entry(...).or_insert_with(...)` call;
  the `AuthorityCell::new` constructor it invokes is now verified, but the
  auth-id alignment itself is still supplied by this trusted postcondition, not
  by exec inspection of `DashMap` contents.
  Downstream callers: `register_handles_primitive`.

- `TrustedVdc::debug_assert_fresh_task_id` (`external_body`)
  Trusted predicate: checks the debug-only duplicate-task-ID condition.
  Justification: debug bookkeeping is concrete runtime state only.
  Downstream callers: `register_handles_primitive` in debug builds.

- `TrustedVdc::register_handles_primitive` (`external_body`)
  Trusted predicate: performs the concrete per-slot handle lookups and establishes
  the post-state relation
  `registered_view_after_verified_rt_registration(...)`.
  Justification: `get_or_create` already narrows the raw `DashMap` entry step,
  but the returned cell/auth-id alignment and the logical transition on
  `registered_view()` / `allocated_task_ids()` still depend on trusted
  postconditions rather than a verified concrete representation.
  Downstream callers: `register_task_bundle_with_state`.

- `TrustedVdc::remove_prior_primitive` (`external_body`)
  Trusted predicate: removes already-waited prior slots from the concrete map
  without changing the logical `registered_view()` or `allocated_task_ids()`.
  Justification: concrete `DashMap::remove` effects are outside Verus; the ghost
  model intentionally ignores this cleanup.
  Downstream callers: `remove_prior`.

### `verified_rt/task.rs`

- `invoke_task_body_with_store` (`external_body`)
  Trusted predicate: invokes the user-supplied task closure once with a borrowed
  `ReadOnly` store handle and returns its value plus write set.
  Justification: the closure body is opaque exec code to Verus. The typestate-only
  store cast was narrowed out to `StoreHandle::as_read_only`.
  Downstream callers: `run_registered_task_concurrent`.

- `materialize_task_invariant_seq` (`external_body`)
  Trusted predicate: reifies the spec sequence
  `task_invariant_seq(invariants, obj_versions)` as a tracked `Seq<ObjInvariant>`.
  Justification: this is the current bridge from a tracked ghost `Map` to a
  positional tracked `Seq`; the tracked projection is not yet expressible as a
  verified local transformation.
  Downstream callers: `run_registered_task_concurrent`.

## Open trust-reduction work

- Replace the remaining `TrustedNotify` ordering assumption in
  `AuthorityCell::{wait,take_waited_permit,publish_permit}` if wakeup-to-permit
  coupling needs to be fully verified end to end.
- Rework `TrustedVdc` so `registered_view()` and `allocated_task_ids()` are
  backed by verified state, which is the prerequisite for shrinking
  `register_handles_primitive`.
- Replace `materialize_task_invariant_seq` if a verified tracked map-to-sequence
  projection pattern becomes available.
