// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Ghost model of the production `VersionedDependencyController`.
//!
//! `DepController` tracks per-object registered versions and links runtime
//! registration to the ghost head state.  `register_task` models the
//! production `get_prior_dependency_and_update` operation: it records
//! per-object `ver+1` and produces a `Permit` whose deps reflect the
//! prior version.
use crate::framework::boundary::{advance_head, head_version};
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// The registered version for `obj` in `ctrl`, defaulting to `INITIAL_VERSION`
/// for objects that have never been registered.
///
/// This mirrors `head_version` in `boundary.rs`: both treat absent entries as
/// starting at `INITIAL_VERSION`, making first-write semantics uniform.
pub open spec fn registered_version(ctrl: DepController, obj: ObjId) -> SeqNum {
    if ctrl.registered.contains_key(obj) {
        ctrl.registered[obj]
    } else {
        SeqNum { value: INITIAL_VERSION }
    }
}

/// Ghost model of the production VersionedDependencyController.
///
/// Tracks the highest registered version for each object.
/// Invariant: `registered[obj] >= head[obj]` for all objects in `registered`.
///
/// **Why `remove_dependency` is not modeled here:**
/// The runtime's `VersionedDependencyController::remove_dependency` removes
/// `(obj, seq_num)` entries from the `DashMap` after a task has awaited its
/// prior dependencies.  This cleanup is invisible to the ghost model because:
///   1. The ghost `DepController` tracks the *highest registered version* per
///      object (`registered[obj]`), not individual `(obj, version)` slots.
///   2. Removal happens only *after* the await completes — the version has
///      already been observed and does not affect `controller_inv`.
///   3. Subsequent tasks create fresh entries at strictly higher versions
///      (via `register_task`), so the removed slot is never read again.
/// Therefore `controller_inv` is preserved across removals without any ghost
/// state update.
pub tracked struct DepController {
    pub ghost registered: Map<ObjId, SeqNum>,
}

/// A registration receipt pairing a permit with updated controller state.
pub tracked struct Registration {
    pub tracked permit: Permit,
    pub tracked controller: DepController,
}

/// Invariant: for every object tracked by the controller,
/// the registered version is at least as large as the head version.
pub open spec fn controller_inv(ctrl: DepController, dep_state: DepState) -> bool {
    forall|obj: ObjId|
        ctrl.registered.contains_key(obj) && dep_state.head.contains_key(obj)
            ==> ctrl.registered[obj].value >= dep_state.head[obj].value
}

/// Bootstrap a controller with initial registrations matching head.
///
/// Trusted: models the initial state of the production controller.
#[verifier::external_body]
pub proof fn init_controller(tracked dep_state: &DepState) -> (tracked ctrl: DepController)
    ensures
        controller_inv(ctrl, *dep_state),
        forall|obj: ObjId|
            dep_state.head.contains_key(obj) ==> ctrl.registered.contains_key(obj)
                && ctrl.registered[obj] == dep_state.head[obj],
{
    unimplemented!()
}

/// Model of `get_prior_dependency_and_update`: for each object in `key_set`,
/// record `registered_version(ctrl, obj) + 1` as the new registered version
/// and produce a permit whose deps contain the prior registered version.
///
/// Per-object semantics (matching production):
/// - `prior_dep[obj] = registered_version(ctrl, obj)` (what the task must wait for)
/// - `registered'[obj] = registered_version(ctrl, obj) + 1` (next task waits for this)
///
/// Objects not yet tracked by the controller (`!ctrl.registered.contains_key(obj)`)
/// are treated as having version `INITIAL_VERSION`, matching the production
/// runtime's initial-version guard (`seq_num > initial_version` skips the prior
/// await).  This allows modeling first writes to brand-new objects.
///
/// Trusted: models the production registration map mutation.
#[verifier::external_body]
pub proof fn register_task(
    tracked ctrl: DepController,
    task_id: TaskId,
    key_set: Set<ObjId>,
    tracked dep_state: &DepState,
) -> (tracked reg: Registration)
    requires
// Overflow guard: registered versions must be below u64::MAX.
// Unregistered objects default to INITIAL_VERSION=2, trivially below MAX.

        forall|obj: ObjId|
            key_set.contains(obj) && ctrl.registered.contains_key(obj)
                ==> ctrl.registered[obj].value < u64::MAX,
        controller_inv(ctrl, *dep_state),
    ensures
// Permit has correct task_id and write set

        reg.permit.task_id == task_id,
        reg.permit.writes == key_set,
        // Permit deps are the prior registered versions (INITIAL_VERSION for new objects)
        forall|obj: ObjId|
            key_set.contains(obj) ==> reg.permit.deps.contains_key(obj) && reg.permit.deps[obj]
                == registered_version(ctrl, obj),
        // Permit deps only contain objects in key_set
        forall|obj: ObjId| reg.permit.deps.contains_key(obj) ==> key_set.contains(obj),
        // Controller registered versions advanced by 1 (using registered_version for new objects)
        forall|obj: ObjId|
            key_set.contains(obj) ==> reg.controller.registered.contains_key(obj)
                && reg.controller.registered[obj].value == registered_version(ctrl, obj).value + 1,
        // Non-key objects unchanged
        forall|obj: ObjId|
            !key_set.contains(obj) && ctrl.registered.contains_key(obj)
                ==> reg.controller.registered.contains_key(obj) && reg.controller.registered[obj]
                == ctrl.registered[obj],
        // Invariant preserved
        controller_inv(reg.controller, *dep_state),
{
    unimplemented!()
}

/// Commit preserves the controller invariant.
///
/// Since `advance_head` only increments versions for written objects,
/// and `registered[obj] >= head[obj]` before the commit, and the
/// registered version for written objects was already bumped by
/// `register_task`, the invariant is maintained.
pub proof fn lemma_commit_preserves_controller_inv(
    ctrl: DepController,
    old_state: DepState,
    new_state: DepState,
    writes: Set<ObjId>,
)
    requires
        controller_inv(ctrl, old_state),
        new_state.head == advance_head(old_state.head, writes),
        // Written objects that exist must have head < u64::MAX
        forall|obj: ObjId|
            writes.contains(obj) && old_state.head.contains_key(obj) ==> old_state.head[obj].value
                < u64::MAX,
        // Controller's registered versions for written objects are at least
        // head_version + 1 (i.e., register_task already bumped them).
        // Uses head_version to cover both existing and new objects.
        forall|obj: ObjId|
            writes.contains(obj) && ctrl.registered.contains_key(obj) ==> ctrl.registered[obj].value
                >= head_version(old_state.head, obj).next_spec().value,
    ensures
        controller_inv(ctrl, new_state),
{
    assert forall|obj: ObjId|
        ctrl.registered.contains_key(obj) && new_state.head.contains_key(
            obj,
        ) implies ctrl.registered[obj].value >= new_state.head[obj].value by {
        if writes.contains(obj) {
            // new_head[obj] = head_version(old, obj).next_spec()
            // registered[obj] >= head_version(old, obj).next_spec().value (precondition)
            // so registered[obj] >= new_head[obj]
            assert(new_state.head[obj] == head_version(old_state.head, obj).next_spec());
            assert(ctrl.registered[obj].value >= head_version(
                old_state.head,
                obj,
            ).next_spec().value);
        } else {
            if old_state.head.contains_key(obj) {
                // Non-written: new_head[obj] = old_head[obj], invariant preserved
                assert(new_state.head[obj] == old_state.head[obj]);
            }
            // If obj not in old_state.head and not written, it's not in new_state.head either

        }
    }
}

} // verus!
