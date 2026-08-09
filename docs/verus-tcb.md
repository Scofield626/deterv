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
  Trusted predicate: applies concrete writes to the runtime store **and mints a
  `Tracked<StoreWitness<S::Value>>` (via `Tracked::assume_new` inside this
  trusted body) whose `store_map()` maps each written object to the supplied
  value**. This postcondition is the value-refinement trust boundary: the
  framework trusts the store to perform the write, and the witness is the
  proof-side reflection of that fact. Because the witness type has no other
  constructor, `commit_effects_concurrent` cannot return without the physical
  write actually running.
  The value claim is stated only for keys occurring **once** in `writes`: an
  unconditional claim would be self-contradictory (hence unsound) for
  duplicate keys, and `writes` comes from an arbitrary user task body, so
  uniqueness cannot be required. Duplicated keys yield no claim.
  Justification: `CommitStore::store_apply` is an external runtime effect.
  Downstream callers: `framework/concurrent_boundary.rs::commit_effects_concurrent`.

- `StoreWitness<V>` (`external_body` tracked struct) + `store_map`
  (`uninterp spec`)
  Trusted predicate: a ghost token attesting to store contents after a write;
  only minted by `apply`.
  Downstream callers: `commit_effects_concurrent`'s value-coupling ensures.

- `StoreWitness::project_slot` (`external_body` proof fn),
  `StoreSlotWitness<V>` (`external_body` tracked struct) + `obj`/`version`
  (`uninterp spec`), `committed_store_value` (`uninterp spec`)
  Trusted predicate: per-slot witness that object `obj` at `version` holds
  `committed_store_value(obj, version)`; minting is justified by write-permit
  serialization of per-object writes.
  Downstream callers: **currently none on the runtime path** — per-slot
  witness threading through the verified handoff is deferred (see
  `value-refinement-design.md` §8).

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
  Downstream callers: none on the verified path (post-Option B,
  `AuthorityCell` uses `GhostOneShot`; retained for harness use).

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
  Downstream callers: none on the verified path (retained for harness use).

- `TrustedNotify::notify_one` (`external_body`)
  Trusted predicate: wakes one waiter on the signal.
  Justification: concrete wakeup semantics live in `std::sync`.
  Downstream callers: none on the verified path (retained for harness use).

- `GhostOneShot<G>` (`external_body` struct) + `new`/`send`/`wait`
  (`external_body`)
  Trusted predicate: a one-shot cross-thread ghost channel with an acceptance
  predicate fixed at construction. `send` consumes a token satisfying the
  predicate and fires the signal; `wait` blocks until sent and returns a token
  satisfying the predicate (`Tracked::assume_new` inside `wait` — **the single
  `assume_new` on the handoff path**). Content is constrained by the channel
  predicate; the trusted part is the cross-thread relay of the one linear
  token (Mutex+Condvar happens-before).
  Downstream callers: `AuthorityCell::{publish_permit, wait_and_take}`.

### `verified_rt/authority_cell.rs`

**Zero trust markers (post-Option B).** `AuthorityCell` is a verified struct
wrapping the SM `Instance` and a `GhostOneShot<phase>` channel;
`publish_permit` runs the verified `do_publish` (deposit into SM storage) and
relays the `Ready` phase token; `wait_and_take` receives it and runs the
verified `do_take` (withdraw), with the returned permit's
`wf`/slot/version/`auth_id` **proven** from the SM invariants. The only trust
on the handoff path is `GhostOneShot::{send, wait}` above.

### `verified_rt/vdc/vdc_exec.rs`

- `TrustedVdc` (`external_body`)
  Trusted predicate: owns the concrete dependency-controller runtime state —
  a `DashMap` plus atomic task-ID counter.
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

- `TrustedVdc::store_genesis_cell` (`external_body`)
  Trusted predicate: pure DashMap storage of an already-created,
  already-published genesis cell plus its `take_cap`; preserves `well_formed`
  and makes no ghost-routing claim.
  Justification: concrete `DashMap::insert` is outside Verus.
  Downstream callers: `pre_publish_initial_cells` (which is itself **verified**
  post-Option B: it performs a real `do_publish` of the genuine initial
  `WritePermit` per object; only this insert is trusted).

- `TrustedVdc::take_terminal_cell_primitive` (`external_body`)
  Trusted predicate: retrieves the terminal `(obj, seq)` cell and its stored,
  never-claimed `take_cap` from the DashMap, with the same linking claims
  registration made when it created the entry (slot identity, auth-id routing,
  cap↔cell instance linking). Surfaces a real stored linear token; the permit
  itself is then obtained via the verified `wait_and_take`.
  The auth-id claim is only sound under the `auth_ids` ghost-map discipline:
  the caller's map must agree with the ids the cells were actually created
  under. That discipline is pinned mechanically — `TrustedVdcState.auth_ids`
  records each object's authority id at genesis (`pre_publish_initial_cells`,
  verified), and the verified wrappers (`take_terminal_cell`,
  `register_task_bundle_with_state`) `require` agreement with the recorded
  map, so no verified caller can launder a mismatched auth-id claim (e.g. via
  a second, re-minted `ConcurrentRtState` on the same VDC).
  Justification: concrete DashMap retrieval is outside Verus; registration-class
  trust (see `register_handles_primitive`).
  Downstream callers: `take_terminal_cell` → `harvest_terminal_permit`
  (verified) → the e2e refinement demo.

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

### `verified_rt/store.rs`

- `InMemoryStore<V>` (`external_body` struct) and its `CommitStore` impl
  (plain Rust outside the `verus!` block)
  Trusted predicate: a DashMap-backed key/value store implementing the
  external `CommitStore` trait faithfully.
  Justification: concrete store implementations are user-provided runtime
  code by design; the framework's trust in them is centralized in
  `StoreHandle` (above).
  Downstream callers: the direct harness and benchmarks.

### `verified_rt/direct/`

The smoke/bench harness drivers (`init_runtime`, `spawn_u64_task{,_detached}`,
`run_throughput_round`, `run_round_verified`, the four `smoke_*` cases, and
`e2e_pool_store`) are `external_body` exec drivers for arbitrary workloads:
they discharge the verified spawn preconditions dynamically
(`TaskSpec::try_new(..).expect(..)`) rather than by proof. They are
measurement/demo scaffolding, not part of the runtime's correctness story.
Exception: `run_refinement_e2e` (`direct/e2e.rs`) is a **verified** driver —
only its `e2e_pool_store` helper (pool/store construction, no ghost claims)
and the task-body closures are unverified.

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
