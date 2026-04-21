# Verified Runtime TCB Inventory

This file is the repo-specific trust inventory for the current Verus proof
surface. It lists every `external_body`, `assume_specification`, and
`uninterp spec` in `framework/` and `verified_rt/`, along with the exact
predicate each trusted item contributes, why it is still trusted, and which
verified call paths depend on it.

Scope notes:

- This inventory covers the current TSM-refactored `verified_rt/` design after
  the authority-cell rollout.
- `#[verifier::external_trait_specification]` items are not listed because the
  inventory focuses on `external_body`, `assume_specification`, and `uninterp spec`.
- User-supplied task bodies and `CommitStore` implementations remain trusted
  runtime code but are not part of this annotation inventory.

## Summary of TSM-refactor trust changes

| Item | Before | After |
|---|---|---|
| `assume(false)` in `authority_cell.rs` | 2 | 0 |
| `materialize_issued_*` escape hatches | 2 | 0 |
| `pending_take_caps` ghost-map apparatus | ~600 LOC | deleted |
| `AuthorityCell` outer struct | `external_body` trusted shell | verified struct with SM instance |
| `AuthorityCell::new` | `external_body` constructor | verified constructor |
| `ConcurrentRtState.write_permit_pool` | ghost permit pool | deleted; initial permits go through `pre_publish_initial_cells` |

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
  Downstream callers: `AuthorityCell::wait_and_take`.

- `TrustedNotify::notify_one` (`external_body`)
  Trusted predicate: wakes one waiter on the signal.
  Justification: concrete wakeup semantics live in `std::sync`.
  Downstream callers: `AuthorityCell::publish_permit`.

### `verified_rt/authority_cell.rs`

`AuthorityCell` is now a **verified struct** wrapping a
`Tracked<AuthorityInstance>` (the SM bundle) and a `TrustedNotify` signal.
`AuthorityCell::new` is a verified constructor that calls the verified
`new_authority_instance` proof function and returns the two one-shot SM tokens.
Zero `assume(false)` in this module.

- `AuthorityCell::publish_permit` (`external_body`)
  Trusted predicate: given a `publish_cap` token (proving the publisher has not
  published before) and a matching `WritePermit` (ghost-only), calls
  `TrustedNotify::notify_one` to wake the successor.
  Justification: `WritePermit` has no exec representation; the ghost hand-off
  cannot be expressed as exec code. SM token linearity (`publish_cap` consumed
  at most once) replaces the prior inline `assume(false)`.
  Downstream callers: `publish_successor_cells` in `task.rs`,
  `pre_publish_initial_cells` in `vdc_exec.rs`.

- `AuthorityCell::wait_and_take` (`external_body`)
  Trusted predicate: given a `take_cap` token, waits on the signal and returns a
  `WritePermit` whose `(obj, version, auth_id)` match the cell's slot and
  `auth_id()`.
  Justification: `WritePermit` has no exec representation; the postcondition
  establishes the permit properties from the SM invariant and
  `publish_permit`'s precondition. SM token linearity (`take_cap` consumed at
  most once) replaces the prior inline `assume(false)`.
  Downstream callers: `wait_and_take_cell` in `task.rs`.

### `verified_rt/vdc/vdc_exec.rs`

- `DebugTaskIdTracker` (`external_body`, both `cfg(debug_assertions)` and
  `cfg(not(debug_assertions))` variants)
  Trusted predicate: opaque helper struct whose concrete layout Verus does not
  inspect. Debug build owns a `DashMap<u64, ()>` of task IDs seen by
  `register_handles_primitive`; release build is a ZST.
  Justification: bookkeeping scaffold for the `debug_assert!` inside
  `assert_fresh`; the field is unused in release builds.
  Downstream callers: `TrustedVdc::new`, `TrustedVdc::debug_assert_fresh_task_id`.

- `DebugTaskIdTracker::new` (`external_body`, both cfg variants)
  Trusted predicate: constructs the tracker (empty `DashMap` in debug, unit in
  release).
  Justification: concrete `DashMap` allocation is outside Verus; no Verus-visible
  postcondition is asserted.
  Downstream callers: `TrustedVdc::new`.

- `DebugTaskIdTracker::assert_fresh` (`external_body`, both cfg variants)
  Trusted predicate: in debug, inserts `task_id` into the seen set and panics
  via `debug_assert!` if it was already present; in release, a no-op.
  Justification: this is a defensive runtime check layered on top of the
  Verus-enforced `!allocated_before.contains(id)` postcondition of
  `next_task_id_primitive` and carries no Verus-visible claim.
  Downstream callers: `TrustedVdc::debug_assert_fresh_task_id`, called from
  `register_handles_primitive` under `cfg(debug_assertions)`.

- `TrustedVdc::debug_assert_fresh_task_id` (`external_body`,
  `cfg(debug_assertions)` only)
  Trusted predicate: thin wrapper forwarding to `DebugTaskIdTracker::assert_fresh`.
  Justification: release builds omit the call entirely; debug builds surface the
  runtime check without any Verus postcondition.
  Downstream callers: `register_handles_primitive`.

- `TrustedVdc` (`external_body`)
  Trusted predicate: owns the concrete dependency-controller runtime state —
  a `DashMap` plus atomic task-ID counter and optional debug bookkeeping.
  Justification: the concrete concurrent map is outside Verus.
  Downstream callers: all verified-runtime registration and cleanup paths.

- `TrustedVdc::registered_view` (`uninterp spec`)
  Trusted predicate: logical map from object IDs to their current registered
  version.
  Justification: no verified concrete/ghost representation ties the `DashMap`
  contents to this logical view. The view is kept consistent through
  `state_matches` and `TrustedVdcState.registered`.
  Downstream callers: all VDC registration, state-matching, and task contracts.

- `TrustedVdc::allocated_task_ids` (`uninterp spec`)
  Trusted predicate: logical set of task IDs already allocated by the runtime.
  Justification: debug/runtime bookkeeping is not represented by verified state.
  Downstream callers: task-ID allocation and `state_matches`.

- `TrustedVdc::new` (`external_body`)
  Trusted predicate: constructs an empty controller whose logical view is empty.
  Justification: concrete `DashMap` allocation is outside Verus.
  Downstream callers: runtime setup and tests.

- `TrustedVdc::next_task_id_primitive` (`external_body`)
  Trusted predicate: returns a fresh task ID and advances the logical allocated
  set accordingly.
  Justification: backed by `AtomicU64` fetch-add; the postcondition that the
  returned ID is not in `allocated_before` is a trusted claim about the
  monotone counter.
  Downstream callers: `next_task_id_with_state`.

- `TrustedVdc::register_handles_primitive` (`external_body`)
  Trusted predicate: given `obj_versions`, iterates each entry once to look up
  or create `(obj, seq)` and `(obj, seq+1)` cells in the DashMap, returns the
  cell vectors and SM one-shot tokens, and establishes
  `registered_view_after_verified_rt_registration(...)` on `registered_view()`.
  Justification: the concrete DashMap entry operations and the cell–auth-id
  alignment are outside Verus; the returned SM tokens are trusted to link to the
  correct cells via the postconditions.
  Cap-availability contract: the precondition
  `obj_versions[i].1 == registered_version_from_view(registered_before, obj_versions[i].0)` (discharged at the caller via
  `lemma_registered_match_entry_at_or_after_initial`) makes the internal
  `Option::take()` calls on `publish_cap` / `take_cap` formally unreachable for
  Verus-verified callers — the `.expect()` sites are defensive runtime checks
  on a Verus-enforced contract, not DAG-misuse landmines.
  Downstream callers: `register_task_bundle_with_state`.

- `TrustedVdc::pre_publish_initial_cells` (`external_body`)
  Trusted predicate: for each object in `init_objs`, creates an
  `(obj, INITIAL_VERSION)` cell, calls `publish_permit` on it immediately (so
  the signal fires before any task waits), and inserts it into the DashMap.
  Consumes the ghost `Map<ObjId, WritePermit>` argument (proof-only).
  Justification: the DashMap insert and immediate publish are concrete runtime
  effects; the ghost permit consumption cannot be verified at exec level.
  Internal trust note: the body at `vdc_exec.rs:417` calls
  `cell.publish_permit(pub_cap, Tracked::assume_new())` to forge the
  `Tracked<WritePermit>` argument to `publish_permit`. Because
  `pre_publish_initial_cells` is itself `external_body`, Verus does not inspect
  this call, so `assume_new()` does not add trust beyond what the enclosing
  `external_body` already grants; the permit-per-object precondition on
  `_initial_permits` is the abstract obligation callers discharge.
  Downstream callers: runtime init path, called once before any tasks are spawned.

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
  Justification: the closure body is opaque exec code to Verus. The typestate
  store cast lives in `StoreHandle::as_read_only`.
  Downstream callers: `run_registered_task_concurrent`.

(`materialize_task_invariant_seq` is now verified — it is a recursive proof
function that clones task-local `Arc<ObjInvariant>` handles into positional
order. The prior `external_body` + `panic!` body is gone. No trust entry.)

## Open trust-reduction work

- **`register_handles_primitive` ghost-map backing (Phase 6, deferred).**
  Back `registered_view()` with a ghost variable inside `TrustedVdcState` rather
  than `uninterp spec`, so the logical registered-map transition is verified and
  only the DashMap cell lookups remain trusted. Deferred because the
  DashMap/ghost-map sync still requires a trusted postcondition and no
  `rw_lock_map`-style Verus primitive is available.

- **`TrustedNotify` wakeup ordering.**
  Replace the `TrustedNotify` ordering assumption in `wait_and_take` if
  wakeup-to-permit coupling needs to be fully verified end to end.
