//! Task registration and the worker lifecycle: acquire, run, commit, and publish.
use std::sync::Arc;
use std::vec::Vec;

use super::completion::{publish_successor_cells, TaskCompletion};
use super::spec::{
    authority_ids, genesis_auth_ids_agree, task_authority_handles, task_inputs, TaskRegistration,
};
use super::TaskHandle;
use crate::framework::commit::commit_effects;
use crate::framework::permissions::{ObjInvariant, Permit, PermitList};
use crate::framework::spec::sequential::{log_task_ids, Transaction};
use crate::framework::spec::task::TaskSemantics;
use crate::framework::store::{
    deterministic_body, reject_access, write_data_objs, writes_within_access, CommitStore,
    ReadWrite, StoreHandle, TaskStore,
};
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{cell_ids, PriorCell, PriorToken};
use crate::verified_rt::pool::{LocalFuture, Submitted, TrustedPool};
use crate::verified_rt::spec::Authorities;
use crate::verified_rt::vdc::{
    first_occurrence_map, lemma_first_occurrence_entry, lemma_next_slot_seq_entry,
    lemma_next_slot_seq_len, lemma_prior_slot_seq_entry_obj, next_slot_seq,
    obj_versions_access_set, obj_versions_match_registered_view, prior_slot_seq,
    registered_view_after_verified_rt_registration, task_spec_well_formed, TaskSpec, VTaskId, Vdc,
    VdcState, VerifiedRtExecHandleBundle,
};
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::{group_seq_lemmas, Seq};

verus! {

/// Verified projection: clone task-local `Arc` handles into positional order.
proof fn collect_authority_handles(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked authority_handles: &IMap<ObjId, Arc<ObjInvariant>>,
) -> (tracked result: Seq<Arc<ObjInvariant>>)
    requires
        forall|obj: ObjId|
            obj_versions_access_set(obj_versions).contains(obj) ==> authority_handles.contains_key(
                obj,
            ),
    ensures
        result == task_authority_handles(*authority_handles, obj_versions),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        Seq::<Arc<ObjInvariant>>::tracked_empty()
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let tracked mut result = collect_authority_handles(prefix, authority_handles);
        let tracked last = authority_handles.tracked_borrow(
            obj_versions[obj_versions.len() - 1].0,
        ).clone();
        result.tracked_push(last);
        assert(obj_versions == prefix.push(obj_versions[obj_versions.len() - 1]));
        assert(task_authority_handles(*authority_handles, obj_versions) == task_authority_handles(
            *authority_handles,
            prefix,
        ).push(authority_handles[obj_versions[obj_versions.len() - 1].0]));
        result
    }
}

/// Submission evidence for one registered task.
#[verifier::reject_recursive_types(T)]
pub(super) enum Spawned<T> {
    Joinable(TaskHandle<T>),
    Detached(Submitted<(T, Tracked<TaskCompletion>)>),
}

/// Share registration and worker construction; only result delivery differs.
pub(super) fn spawn_task_impl<
    S: CommitStore + 'static,
    F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(
    pool: &TrustedPool,
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: &mut Vdc,
    task_spec: TaskSpec,
    task: VTaskId,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(authorities): Tracked<&Authorities>,
    Ghost(semantics): Ghost<TaskSemantics<S::Value, T>>,
    body: F,
    detached: bool,
) -> (result: Spawned<T>)
    requires
        old(vdc).cells_match(*old(vdc_state)),
        forall|view: &TaskStore<S>| body.requires((view,)),
        deterministic_body(body, semantics),
        old(vdc_state).wf(),
        !old(vdc_state).is_closed(),
        old(vdc_state).allocated_task_ids().contains(task.id()),
        !log_task_ids(old(vdc_state).log()).contains(task.id()),
        obj_versions_match_registered_view(old(vdc_state).registered(), task_spec.view()),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered().contains_key(obj) ==> old(vdc_state).registered()[obj].value
                < MAX_VERSION,
        authorities.wf(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj)
                ==> authorities.handles.contains_key(obj),
        genesis_auth_ids_agree(*old(vdc_state), authorities.handles, task_spec.view()),
    ensures
        vdc.cells_match(*vdc_state),
        vdc.next_id() == old(vdc).next_id(),
        vdc_state.wf(),
        !vdc_state.is_closed(),
        vdc_state.allocated_task_ids() == old(vdc_state).allocated_task_ids(),
        vdc_state.completed() == old(vdc_state).completed(),
        vdc_state.auth_ids() == old(vdc_state).auth_ids(),
        vdc_state.log() == old(vdc_state).log().push(
            Transaction {
                task_id: task.id(),
                access_set: obj_versions_access_set(task_spec.view()),
            },
        ),
        registered_view_after_verified_rt_registration(
            old(vdc_state).registered(),
            vdc_state.registered(),
            task_spec.view(),
        ),
        vdc_state.keeps_outputs(*old(vdc_state)),
        // Both branches submit the worker, so the registered task can run.
        match result {
            Spawned::Joinable(handle) => !detached && handle.wf() && handle.task_id() == task.id()
                && vdc_state.registered_outputs(task.id(), handle.outputs()) && handle.result()
                == semantics(task_inputs(*store, authorities.handles, task_spec.view())).result,
            Spawned::Detached(submitted) => detached && forall|out: (T, Tracked<TaskCompletion>)|
                #![trigger submitted.predicate(out)]
                submitted.predicate(out) ==> out.1@.task_id() == task.id(),
        },
{
    let task_id = task.get_id();
    let ghost auth_ids = authority_ids(authorities.handles);
    proof {
        use_type_invariant(&task_spec);
    }
    let exec_bundle = vdc.register_task_bundle_with_state(
        task,
        &task_spec,
        Ghost(auth_ids),
        Tracked(vdc_state),
    );
    let tracked authority_handles = collect_authority_handles(
        task_spec.view(),
        &authorities.handles,
    );
    let registration = TaskRegistration {
        exec_bundle,
        authority_handles: Tracked(authority_handles),
    };
    proof {
        lemma_next_slot_seq_len(task_spec.view());
        assert forall|i: int| #![auto] 0 <= i < task_spec.view().len() implies {
            &&& registration.authority_handles@[i].constant().0 == task_spec.view()[i].0
            &&& registration.exec_bundle.prior_cells[i].slot() == prior_slot_seq(
                task_spec.view(),
            )[i]
            &&& registration.exec_bundle.prior_cells[i].auth_id()
                == registration.authority_handles@[i].constant().1
            &&& registration.exec_bundle.next_cells[i].slot() == next_slot_seq(task_spec.view())[i]
            &&& registration.exec_bundle.next_cells[i].auth_id()
                == registration.authority_handles@[i].constant().1
        } by {
            lemma_prior_slot_seq_entry_obj(task_spec.view(), i);
            lemma_next_slot_seq_entry(task_spec.view(), i);
        }
    }
    let ghost outputs = cell_ids(registration.exec_bundle.next_cells@);
    let ghost result = semantics(task_inputs(*store, authorities.handles, task_spec.view())).result;
    let obj_versions = task_spec.into_vec();
    let worker = move || -> (future: LocalFuture<(T, Tracked<TaskCompletion>)>)
        ensures
            forall|out: (T, Tracked<TaskCompletion>)| #[trigger]
                future.predicate(out) ==> out.1@.task_id() == task_id && out.1@.outputs()
                    == outputs && out.0 == result,
        {
            LocalFuture::new(
                run_registered_task(
                    store,
                    task_id,
                    obj_versions,
                    registration,
                    Ghost(auth_ids),
                    Ghost(semantics),
                    body,
                ),
            )
        };
    if detached {
        Spawned::Detached(pool.submit_detached(worker))
    } else {
        let handle = pool.submit(worker);
        Spawned::Joinable(
            TaskHandle {
                handle,
                task_id: Ghost(task_id),
                outputs: Ghost(outputs),
                result: Ghost(result),
            },
        )
    }
}

async fn run_registered_task<
    S: CommitStore + 'static,
    F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(
    store: Arc<StoreHandle<S, ReadWrite>>,
    task_id: TaskId,
    obj_versions: Vec<(ObjId, SeqNum)>,
    registration: TaskRegistration,
    auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
    semantics: Ghost<TaskSemantics<S::Value, T>>,
    body: F,
) -> (result: (T, Tracked<TaskCompletion>))
    requires
        forall|view: &TaskStore<S>| body.requires((view,)),
        deterministic_body(body, semantics@),
        registration.wf(obj_versions@),
        forall|i: int|
            #![trigger obj_versions@[i]]
            0 <= i < obj_versions.len() ==> auth_ids@.contains_key(obj_versions@[i].0)
                && auth_ids@[obj_versions@[i].0] == registration.authority_handles@[i].constant().1,
    ensures
        result.1@.task_id() == task_id,
        result.1@.outputs() == cell_ids(registration.exec_bundle.next_cells@),
        result.0 == semantics@(
            store.values_at(auth_ids@, first_occurrence_map(obj_versions@)),
        ).result,
{
    let TaskRegistration { exec_bundle, authority_handles: Tracked(authority_handles) } =
        registration;
    let VerifiedRtExecHandleBundle {
        prior_cells,
        next_cells,
        prior_take_caps: Tracked(mut take_caps),
        initial_permits: Tracked(mut initial_permits),
        next_publish_caps: Tracked(publish_caps),
    } = exec_bundle;

    // Acquire permits in reverse order, then prepend each to preserve task order.
    let tracked mut prior_permits = Seq::<Permit>::tracked_empty();
    broadcast use group_seq_lemmas;

    let mut remaining = prior_cells.len();
    while remaining > 0
        invariant
            remaining <= prior_cells.len(),
            take_caps.len() == remaining,
            task_spec_well_formed(obj_versions@),
            prior_cells.len() == obj_versions.len(),
            prior_permits.len() == prior_cells.len() - remaining,
            forall|k: int|
                #![auto]
                0 <= k < take_caps.len() ==> prior_cells@[k].accepts_input(
                    take_caps[k],
                    initial_permits,
                ),
            // Dependency slots stay fixed while their permits are acquired.
            forall|k: int|
                #![trigger prior_cells@[k].slot()]
                0 <= k < prior_cells.len() ==> prior_cells@[k].slot() == obj_versions@[k],
            // Collected permits cover the suffix in task order.
            forall|k: int|
                #![auto]
                0 <= k < prior_permits.len() ==> prior_permits[k].wf() && prior_permits[k].obj
                    == obj_versions@[remaining as int + k].0 && prior_permits[k].version()
                    == obj_versions@[remaining as int + k].1 && prior_permits[k].auth_id
                    == prior_cells@[remaining as int + k].auth_id(),
        decreases remaining,
    {
        let tracked token;
        proof {
            let ghost previous_initial = initial_permits;
            let ghost previous_caps = take_caps;
            let tracked cap = take_caps.tracked_pop();
            token =
            match &prior_cells@[remaining - 1] {
                PriorCell::Initial(ids) => PriorToken::Initial(
                    initial_permits.tracked_remove(ids@.0),
                ),
                PriorCell::Predecessor(_) => PriorToken::Predecessor(cap.tracked_unwrap()),
            };
            assert forall|k: int|
                #![auto]
                0 <= k < remaining - 1 implies prior_cells@[k].accepts_input(
                take_caps[k],
                initial_permits,
            ) by {
                assert(prior_cells@[k].accepts_input(previous_caps[k], previous_initial));
                lemma_prior_slot_seq_entry_obj(obj_versions@, k);
                lemma_prior_slot_seq_entry_obj(obj_versions@, remaining - 1);
                assert(prior_cells@[k].slot().0 != prior_cells@[remaining - 1].slot().0);
            }
        }
        let Tracked(permit) = prior_cells[remaining - 1].wait_and_take(Tracked(token)).await ;
        proof {
            prior_permits.tracked_insert(0, permit);
        }
        remaining -= 1;
    }

    // Hold all permits while the body reads and returns its writes.

    let ghost versions = first_occurrence_map(obj_versions@);
    proof {
        assert forall|i: int| 0 <= i < obj_versions.len() implies #[trigger] obj_versions@[i]
            == obj_versions@[i] && versions.contains_key(obj_versions@[i].0)
            && versions[obj_versions@[i].0] == obj_versions@[i].1 by {
            lemma_first_occurrence_entry(obj_versions@, i);
        }
    }
    let view = TaskStore::new(
        &*store,
        &obj_versions,
        Tracked(&prior_permits),
        auth_ids,
        Ghost(versions),
    );
    let (value, write_data) = body(&view);
    if !writes_within_access(&write_data, &obj_versions) {
        reject_access();
    }
    let permits = PermitList { len: obj_versions.len(), permits: Tracked(prior_permits) };
    proof {
        assert forall|i: int|
            #![trigger permits.view()[i].obj]
            #![trigger obj_versions@[i].0]
            0 <= i < obj_versions.len() implies permits.view()[i].obj == obj_versions@[i].0 by {}
        assert(permits.objs() =~= write_data_objs(obj_versions@));
    }
    let committed = commit_effects(
        &*store,
        task_id,
        &write_data,
        Tracked(&authority_handles),
        permits,
    );

    let ghost advanced = committed.permits();
    proof {
        lemma_next_slot_seq_len(obj_versions@);
        assert forall|i: int| #![auto] 0 <= i < next_cells.len() implies {
            &&& advanced.view()[i].obj == next_cells@[i].slot().0
            &&& advanced.view()[i].version() == next_cells@[i].slot().1
            &&& advanced.view()[i].auth_id == next_cells@[i].auth_id()
        } by {
            lemma_next_slot_seq_entry(obj_versions@, i);
            // Instantiate registration at i, which links the cell's auth id to the permit's.
            assert(next_cells@[i].slot() == next_slot_seq(obj_versions@)[i]);
        }
    }
    let completion = publish_successor_cells(
        &next_cells,
        Tracked(publish_caps),
        committed,
        Ghost(store.id()),
        Ghost(task_id),
        Ghost(write_data@),
    );
    (value, completion)
}

} // verus!
