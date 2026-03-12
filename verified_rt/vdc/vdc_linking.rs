// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use super::vdc_exec::VerifiedVdcState;
use super::vdc_model::{first_occurrence_map, obj_versions_write_set};
use crate::framework::boundary::head_version;
use crate::framework::ghost_state::{DepState, Permit};
use crate::framework::types::*;
use crate::sync::pessimistic::dep_controller::{
    controller_inv, register_task, registered_version, DepController, Registration,
};
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

impl VerifiedVdcState {
    /// The tracked controller view corresponding to this verified-runtime state token.
    pub(crate) open spec fn controller(self) -> DepController {
        DepController { registered: self.registered }
    }
}

/// Verified-runtime-specific runtime consistency assumption:
/// the first occurrence of each object in `obj_versions` matches the
/// controller's registered prior version for that object.
pub(crate) open spec fn obj_versions_match_registered(
    ctrl: DepController,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj] == registered_version(ctrl, obj)
}

/// The permit deps exactly match the verified runtime's first-occurrence dedup view.
pub(crate) open spec fn permit_matches_first_occurrence(
    permit: Permit,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> permit.deps.contains_key(obj)
            && permit.deps[obj] == first_occurrence_map(obj_versions)[obj]
    &&& forall|obj: ObjId|
        permit.deps.contains_key(obj) ==> obj_versions_write_set(obj_versions).contains(obj)
}

/// Proof-carrying verified-runtime registration result.
///
/// The permit already contains the waited dependency versions and successor
/// slot versions, so the registration result only needs to return the permit
/// and updated controller.
pub(crate) tracked struct VerifiedRtRegistrationWitness {
    pub(crate) tracked permit: Permit,
    pub(crate) tracked controller: DepController,
}

pub(crate) proof fn lemma_registered_versions_below_max(ctrl: DepController, writes: Set<ObjId>)
    requires
        forall|obj: ObjId|
            writes.contains(obj) && ctrl.registered.contains_key(obj) ==> ctrl.registered[obj].value
                < u64::MAX,
    ensures
        forall|obj: ObjId| writes.contains(obj) ==> registered_version(ctrl, obj).value < u64::MAX,
{
    assert forall|obj: ObjId| writes.contains(obj) implies registered_version(ctrl, obj).value
        < u64::MAX by {
        if ctrl.registered.contains_key(obj) {
            assert(registered_version(ctrl, obj) == ctrl.registered[obj]);
            assert(ctrl.registered[obj].value < u64::MAX);
        } else {
            assert(registered_version(ctrl, obj).value == INITIAL_VERSION);
        }
    }
}

/// Verified-runtime registration model returned as a permit + updated
/// controller pair.
pub(crate) proof fn register_task_model(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked ctrl: DepController,
    tracked dep_state: &DepState,
) -> (tracked witness: VerifiedRtRegistrationWitness)
    requires
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && ctrl.registered.contains_key(obj)
                ==> ctrl.registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> registered_version(
                ctrl,
                obj,
            ).value >= head_version(dep_state.head, obj).value,
        controller_inv(ctrl, *dep_state),
    ensures
        witness.permit.task_id == task_id,
        witness.permit.writes == obj_versions_write_set(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> witness.permit.deps.contains_key(
                obj,
            ) && witness.permit.deps[obj] == registered_version(ctrl, obj),
        forall|obj: ObjId|
            witness.permit.deps.contains_key(obj) ==> obj_versions_write_set(obj_versions).contains(
                obj,
            ),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj)
                ==> witness.controller.registered.contains_key(obj)
                && witness.controller.registered[obj].value == registered_version(ctrl, obj).value
                + 1,
        obj_versions_match_registered(ctrl, obj_versions) ==> permit_matches_first_occurrence(
            witness.permit,
            obj_versions,
        ),
        controller_inv(witness.controller, *dep_state),
{
    let ghost writes = obj_versions_write_set(obj_versions);
    let tracked registration = register_task(ctrl, task_id, writes, dep_state);
    let tracked Registration { permit, controller } = registration;
    lemma_registered_versions_below_max(ctrl, writes);

    assert(obj_versions_match_registered(ctrl, obj_versions) ==> permit_matches_first_occurrence(
        permit,
        obj_versions,
    )) by {
        if obj_versions_match_registered(ctrl, obj_versions) {
            assert forall|obj: ObjId|
                obj_versions_write_set(obj_versions).contains(obj) implies permit.deps.contains_key(
                obj,
            ) && permit.deps[obj] == first_occurrence_map(obj_versions)[obj] by {
                assert(permit.deps.contains_key(obj));
                assert(permit.deps[obj] == registered_version(ctrl, obj));
                assert(first_occurrence_map(obj_versions).contains_key(obj));
                assert(first_occurrence_map(obj_versions)[obj] == registered_version(ctrl, obj));
            }
            assert forall|obj: ObjId| permit.deps.contains_key(obj) implies obj_versions_write_set(
                obj_versions,
            ).contains(obj) by {
                assert(writes.contains(obj));
            }
        }
    }

    assert forall|obj: ObjId| permit.writes.contains(obj) implies permit.deps.contains_key(obj)
        && permit.deps[obj].value < u64::MAX by {
        assert(obj_versions_write_set(obj_versions).contains(obj));
        assert(permit.deps.contains_key(obj));
        assert(permit.deps[obj] == registered_version(ctrl, obj));
    }
    let tracked witness = VerifiedRtRegistrationWitness { permit: permit, controller: controller };
    witness
}

} // verus!
