//! Verified registration and closure steps that update `VdcState`.
use std::vec::Vec;

use super::cells::VerifiedRtExecHandleBundle;
use super::controller::{VTaskId, Vdc};
use super::proof::{
    lemma_next_slot_seq_entry, lemma_next_slot_seq_len, lemma_prior_slot_seq_entry,
    lemma_prior_slot_seq_entry_obj, lemma_registered_match_entry_at_or_after_initial,
};
use super::spec::{
    next_slot_seq, obj_versions_access_set, obj_versions_match_registered_view, prior_slot_seq,
    registered_view_after_verified_rt_registration, VdcState,
};
use super::task_spec::TaskSpec;
use crate::framework::permissions::Permit;
use crate::framework::spec::sequential::{log_task_ids, sequential_execution, Transaction};
use crate::framework::types::*;
use crate::verified_rt::authority_cell::cell_ids;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

impl Vdc {
    /// Keep initial permissions in erased coordinator state for direct first-access transfer.
    pub fn register_initial_permissions(
        &self,
        init_objs: &Vec<ObjId>,
        Tracked(initial_permits): Tracked<IMap<ObjId, Permit>>,
        Tracked(state): Tracked<&mut VdcState>,
    )
        requires
            self.cells_match(*old(state)),
            old(state).wf(),
            !old(state).is_closed(),
            forall|a: int, b: int|
                #![auto]
                0 <= a < b < init_objs@.len() ==> init_objs@[a] != init_objs@[b],
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> initial_permits.contains_key(init_objs@[i])
                    && initial_permits[init_objs@[i]].obj == init_objs@[i]
                    && initial_permits[init_objs@[i]].version().value == INITIAL_VERSION
                    && initial_permits[init_objs@[i]].wf(),
            // Genesis is once-per-object: nothing may already be recorded.
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> !old(state).auth_ids().contains_key(init_objs@[i]),
        ensures
            self.cells_match(*state),
            state.wf(),
            !state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.cells() == old(state).cells(),
            // The recorded authority ids: exactly the genesis permits' ids.
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> state.auth_ids().contains_key(init_objs@[i])
                    && state.auth_ids()[init_objs@[i]] == initial_permits[init_objs@[i]].auth_id,
            forall|o: ObjId|
                #![auto]
                old(state).auth_ids().contains_key(o) ==> state.auth_ids().contains_key(o)
                    && state.auth_ids()[o] == old(state).auth_ids()[o],
            forall|o: ObjId|
                #![auto]
                state.auth_ids().contains_key(o) <==> (old(state).auth_ids().contains_key(o)
                    || exists|i: int| 0 <= i < init_objs@.len() && init_objs@[i] == o),
    {
        proof {
            broadcast use vstd::imap::group_imap_lemmas;
            broadcast use vstd::iset::group_iset_lemmas;

            let ghost objects = ISet::new(
                |obj: ObjId|
                    exists|i: int| 0 <= i < init_objs@.len() && #[trigger] init_objs@[i] == obj,
            );
            assert(objects.subset_of(initial_permits.dom()));
            let tracked mut available = initial_permits;
            let tracked initial = available.tracked_remove_keys(objects);
            state.record_initial_permits(initial);
        }
    }

    /// Register the task, record its access set, and return the cells its worker uses.
    pub(crate) fn register_task_bundle_with_state(
        &mut self,
        task: VTaskId,
        task_spec: &TaskSpec,
        Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>,
        Tracked(state): Tracked<&mut VdcState>,
    ) -> (result: VerifiedRtExecHandleBundle)
        requires
            old(self).cells_match(*old(state)),
            old(state).wf(),
            !old(state).is_closed(),
            old(state).allocated_task_ids().contains(task.id()),
            !log_task_ids(old(state).log()).contains(task.id()),
            obj_versions_match_registered_view(old(state).registered(), task_spec.view()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(task_spec.view()).contains(obj) ==> auth_ids.contains_key(
                    obj,
                ),
            // Use the setup authorities so the returned cells match this run's initial permissions.
            forall|obj: ObjId| #[trigger]
                obj_versions_access_set(task_spec.view()).contains(obj) ==> old(
                    state,
                ).auth_ids().contains_key(obj) && old(state).auth_ids()[obj] == auth_ids[obj],
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(task_spec.view()).contains(obj) && old(
                    state,
                ).registered().contains_key(obj) ==> old(state).registered()[obj].value
                    < MAX_VERSION,
        ensures
            self.cells_match(*state),
            self.next_id() == old(self).next_id(),
            state.wf(),
            !state.is_closed(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
            state.log() == old(state).log().push(
                Transaction {
                    task_id: task.id(),
                    access_set: obj_versions_access_set(task_spec.view()),
                },
            ),
            registered_view_after_verified_rt_registration(
                old(state).registered(),
                state.registered(),
                task_spec.view(),
            ),
            result.prior_cells.len() == prior_slot_seq(task_spec.view()).len(),
            forall|i: int|
                #![trigger result.prior_cells[i]]
                0 <= i < result.prior_cells.len() ==> (result.prior_cells[i] is Initial
                    <==> task_spec.view()[i].1.value == INITIAL_VERSION),
            result.next_cells.len() == next_slot_seq(task_spec.view()).len(),
            result.prior_take_caps@.len() == result.prior_cells.len(),
            result.next_publish_caps@.len() == result.next_cells.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].slot()
                    == prior_slot_seq(task_spec.view())[i],
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].slot().1
                    == sequential_execution(old(state).log()).get_version(
                    result.prior_cells[i].slot().0,
                ),
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].auth_id()
                    == auth_ids[prior_slot_seq(task_spec.view())[i].0],
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_cells[i].slot() == next_slot_seq(
                    task_spec.view(),
                )[i],
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_cells[i].auth_id()
                    == auth_ids[next_slot_seq(task_spec.view())[i].0],
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].accepts_input(
                    result.prior_take_caps@[i],
                    result.initial_permits@,
                ),
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_publish_caps@[i].instance_id()
                    == result.next_cells[i].inst_id(),
            state.registered_outputs(task.id(), cell_ids(result.next_cells@)),
            state.keeps_outputs(*old(state)),
            // Each predecessor is the recorded cell for its slot, so its producer's receipt covers it.
            forall|i: int|
                #![trigger result.prior_cells[i]]
                0 <= i < result.prior_cells.len() && result.prior_cells[i] is Predecessor
                    ==> state.cells().contains_key(result.prior_cells[i].slot())
                    && result.prior_cells[i]->Predecessor_0.inst_id()
                    == state.cells()[result.prior_cells[i].slot()],
    {
        proof {
            use_type_invariant(task_spec);
            lemma_next_slot_seq_len(task_spec.view());
        }
        let ghost task_id = task.id();
        let ghost old_log = state.log();
        let ghost old_registered = state.registered();
        let ghost access = obj_versions_access_set(task_spec.view());
        let VerifiedRtExecHandleBundle {
            prior_cells,
            next_cells,
            prior_take_caps: Tracked(prior_take_caps),
            initial_permits: _,
            next_publish_caps: Tracked(next_publish_caps),
        } = self.claim_task_cells(task_spec, Tracked(&*state));
        proof {
            assert forall|i: int|
                #![trigger prior_cells[i]]
                #![trigger next_cells[i]]
                0 <= i < prior_cells.len() implies {
                &&& prior_cells[i].slot().1 == sequential_execution(old_log).get_version(
                    prior_cells[i].slot().0,
                )
                &&& prior_cells[i].auth_id() == auth_ids[prior_slot_seq(task_spec.view())[i].0]
                &&& next_cells[i].slot() == next_slot_seq(task_spec.view())[i]
                &&& next_cells[i].auth_id() == auth_ids[next_slot_seq(task_spec.view())[i].0]
            } by {
                lemma_prior_slot_seq_entry(task_spec.view(), i);
                lemma_prior_slot_seq_entry_obj(task_spec.view(), i);
                lemma_next_slot_seq_entry(task_spec.view(), i);
                lemma_registered_match_entry_at_or_after_initial(
                    old_registered,
                    task_spec.view(),
                    i,
                );
                state.lemma_registered_input_version(prior_cells[i].slot().0);
            }
        }
        let tracked initial_permits;
        proof {
            initial_permits = state.record_registration(task_id, task_spec.view(), next_cells@);
            // The relational registration contract needs the extensional domain.
            assert(state.registered().dom() =~= old_registered.dom().union(access));
            assert forall|i: int|
                #![trigger prior_cells[i]]
                0 <= i < prior_cells.len() implies prior_cells[i].accepts_input(
                prior_take_caps[i],
                initial_permits,
            ) by {
                lemma_prior_slot_seq_entry_obj(task_spec.view(), i);
                lemma_registered_match_entry_at_or_after_initial(
                    old_registered,
                    task_spec.view(),
                    i,
                );
                if prior_cells[i] is Initial {
                    let obj = prior_cells[i].slot().0;
                    assert(!old_registered.contains_key(obj));
                    assert(initial_permits.contains_key(obj));
                }
            }
        }
        VerifiedRtExecHandleBundle {
            prior_cells,
            next_cells,
            prior_take_caps: Tracked(prior_take_caps),
            initial_permits: Tracked(initial_permits),
            next_publish_caps: Tracked(next_publish_caps),
        }
    }

    /// End registration permanently before extracting any terminal capability.
    /// This does not wait for workers; terminal collection later needs each final receipt.
    pub proof fn close(&self, tracked state: &mut VdcState)
        requires
            old(state).wf(),
            !old(state).is_closed(),
        ensures
            state.wf(),
            state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
            state.claimed_terminal_objects() == ISet::<ObjId>::empty(),
            state.cells() == old(state).cells(),
    {
        state.close();
    }
}

} // verus!
