//! Verified registration and closure steps that update `VdcState`.
use super::cells::VerifiedRtExecHandleBundle;
use super::controller::{VTaskId, Vdc};
use super::proof::lemma_registered_match_entry_at_or_after_initial;
use super::spec::{
    obj_versions_access_set, obj_versions_match_registered_view, registered_task, VdcState, VdcView,
};
use super::task_spec::TaskSpec;
use crate::framework::spec::sequential::log_task_ids;
use crate::framework::types::*;
use crate::verified_rt::authority_cell::cell_ids;
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

impl Vdc {
    /// Register the task, record its access set, and return the cells its worker uses.
    pub(crate) fn register_task_bundle_with_state(
        &mut self,
        task: VTaskId,
        task_spec: &TaskSpec,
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
                obj_versions_access_set(task_spec.view()).contains(obj) ==> old(
                    state,
                ).auth_ids().contains_key(obj),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(task_spec.view()).contains(obj) && old(
                    state,
                ).registered().contains_key(obj) ==> old(state).registered()[obj].value
                    < MAX_VERSION,
        ensures
            self.cells_match(*state),
            self.next_id() == old(self).next_id(),
            registered_task(*old(state), *state, task.id(), task_spec.view()),
            result.matches(task_spec.view(), old(state).auth_ids(), old(state).cells()),
            forall|i: int|
                #![trigger result.prior_cells[i]]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].accepts_input(
                    result.prior_take_caps@[i],
                    result.initial_permits@,
                ),
            state.registered_outputs(task.id(), cell_ids(result.next_cells@)),
    {
        proof {
            use_type_invariant(task_spec);
        }
        let ghost task_id = task.id();
        let ghost old_registered = state.registered();
        let ghost access = obj_versions_access_set(task_spec.view());
        let VerifiedRtExecHandleBundle {
            prior_cells,
            next_cells,
            prior_take_caps: Tracked(prior_take_caps),
            initial_permits: _,
            next_publish_caps: Tracked(next_publish_caps),
        } = self.claim_task_cells(task_spec, Tracked(&*state));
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
                assert(access.contains(task_spec.view()[i].0));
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
    pub(crate) proof fn close(&self, tracked state: &mut VdcState)
        requires
            old(state).wf(),
            !old(state).is_closed(),
        ensures
            state.wf(),
            state@ == (VdcView {
                closed: true,
                claimed_terminal_objects: ISet::empty(),
                ..old(state)@
            }),
    {
        state.close();
    }
}

} // verus!
