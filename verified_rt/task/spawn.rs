//! Task registration and the worker lifecycle: acquire, invoke, commit, and publish.
use std::sync::Arc;
use std::vec::Vec;

use super::completion::{publish_successor_cells, TaskCompletion};
use super::spec::committed;
use super::TaskHandle;
use crate::framework::commit::commit_effects;
use crate::framework::permissions::{permit_for, ObjInvariant, Permit, PermitList};
use crate::framework::proof::task::lemma_apply_writes_get;
use crate::framework::spec::task::{apply_writes, reads_determine_output, Task};
use crate::framework::store::{
    holds_all, objs_of, reject_access, writes_within_access, CommitStore, ReadWrite, StoreHandle,
    TaskStore,
};
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{cell_ids, PriorCell};
use crate::verified_rt::pool::{LocalFuture, Submitted, TrustedPool};
use crate::verified_rt::spec::{agrees, Authorities};
use crate::verified_rt::vdc::{
    declared_versions, lemma_declared_versions, registered_task, spawn_requires,
    task_spec_well_formed, TaskCells, TaskSpec, VTaskId, Vdc, VdcState,
};
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Verified projection: clone task-local `Arc` handles into positional order.
pub(crate) proof fn collect_authority_handles(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked authority_handles: &IMap<ObjId, Arc<ObjInvariant>>,
) -> (tracked result: Seq<Arc<ObjInvariant>>)
    requires
        forall|obj: ObjId|
            objs_of(obj_versions).contains(obj) ==> authority_handles.contains_key(obj),
    ensures
        result.len() == obj_versions.len(),
        forall|i: int|
            0 <= i < obj_versions.len() ==> #[trigger] result[i]
                == authority_handles[obj_versions[i].0],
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
        result
    }
}

/// Submission evidence for one registered task.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
pub(in crate::verified_rt) enum Spawned<S: CommitStore, T: Task<S::Value>> {
    Joinable(TaskHandle<S, T>),
    Detached(Submitted<(T::Output, Tracked<TaskCompletion>)>),
}

/// Share registration and worker construction; only result delivery differs.
pub(in crate::verified_rt) fn spawn_task_impl<
    S: CommitStore + 'static,
    R: Send + 'static,
    T: Task<S::Value, Output = R> + Send + 'static,
>(
    pool: &TrustedPool,
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: &mut Vdc,
    task_spec: TaskSpec,
    task: VTaskId,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(authorities): Tracked<&Authorities>,
    body: T,
    detached: bool,
) -> (result: Spawned<S, T>)
    requires
        old(vdc_state).wf(),
        agrees(*old(vdc), *old(vdc_state), *authorities),
        old(vdc).cells_match(*old(vdc_state), store.id()),
        spawn_requires(*old(vdc_state), task.id(), task_spec.view()),
    ensures
        agrees(*vdc, *vdc_state, *authorities),
        vdc.cells_match(*vdc_state, store.id()),
        registered_task(*old(vdc_state), *vdc_state, task.id(), task_spec.view()),
        // Both branches submit the worker, so the registered task can run.
        match result {
            Spawned::Joinable(handle) => !detached && handle.wf() && handle.task_id() == task.id()
                && vdc_state.registered_outputs(task.id(), handle.outputs()) && handle.task()
                == body && handle.store() == *store && handle.auth_ids() == old(vdc_state).auth_ids()
                && handle.versions() == declared_versions(task_spec.view()),
            Spawned::Detached(submitted) => detached && forall|out: (R, Tracked<TaskCompletion>)|
                #![trigger submitted.predicate(out)]
                submitted.predicate(out) ==> out.1@.task_id() == task.id(),
        },
{
    let task_id = task.get_id();
    let ghost auth_ids = vdc_state.auth_ids();
    let ghost ids = vdc_state.cells();
    proof {
        use_type_invariant(&task_spec);
    }
    let cells = vdc.register_task(task, &task_spec, Tracked(vdc_state), Ghost(store.id()));
    let tracked authority_handles = collect_authority_handles(
        task_spec.view(),
        &authorities.handles,
    );
    let ghost outputs = cell_ids(cells.next_cells@);
    let ghost versions = declared_versions(task_spec.view());
    proof {
        // Declared objects are in the access set, so each has an authority.
        lemma_declared_versions(task_spec.view());
        // Each declared object's next version is a successor cell.
        assert forall|obj: ObjId| #[trigger]
            versions.contains_key(obj) implies outputs.contains_key(
            (obj, versions[obj].next_spec()),
        ) by {
            let i = choose|i: int|
                0 <= i < task_spec.view().len() && #[trigger] task_spec.view()[i].0 == obj;
            assert(cells.next_cells@[i].slot() == (obj, versions[obj].next_spec()));
        }
    }
    let ghost shared = store;
    let ghost spawned = body;
    let ghost result = spawned.semantics(store.values_at(auth_ids, versions)).result;
    let obj_versions = task_spec.into_vec();
    let worker = move || -> (future: LocalFuture<(R, Tracked<TaskCompletion>)>)
        ensures
            forall|out: (R, Tracked<TaskCompletion>)| #[trigger]
                future.predicate(out) ==> out.1@.task_id() == task_id && out.1@.outputs() == outputs
                    && out.0 == result && committed(
                    *shared,
                    auth_ids,
                    versions,
                    |state| spawned.semantics(state),
                ),
        {
            LocalFuture::new(
                run_registered_task(
                    store,
                    task_id,
                    obj_versions,
                    cells,
                    Tracked(authority_handles),
                    Ghost(auth_ids),
                    Ghost(ids),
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
                task: Ghost(spawned),
                store: Ghost(shared),
                auth_ids: Ghost(auth_ids),
                versions: Ghost(versions),
            },
        )
    }
}

pub(crate) async fn run_registered_task<
    S: CommitStore + 'static,
    R: Send + 'static,
    T: Task<S::Value, Output = R> + Send + 'static,
>(
    store: Arc<StoreHandle<S, ReadWrite>>,
    task_id: TaskId,
    obj_versions: Vec<(ObjId, SeqNum)>,
    cells: TaskCells,
    authority_handles: Tracked<Seq<Arc<ObjInvariant>>>,
    auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
    ids: Ghost<IMap<ObjKey, InstanceId>>,
    body: T,
) -> (result: (R, Tracked<TaskCompletion>))
    requires
        task_spec_well_formed(obj_versions@),
        cells.matches(obj_versions@, auth_ids@, ids@, store.id()),
        authority_handles@.len() == obj_versions.len(),
        forall|i: int|
            #![trigger authority_handles@[i].constant()]
            #![trigger obj_versions@[i]]
            0 <= i < obj_versions.len() ==> auth_ids@.contains_key(obj_versions@[i].0)
                && authority_handles@[i].constant() == (
                obj_versions@[i].0,
                auth_ids@[obj_versions@[i].0],
            ),
        forall|i: int|
            #![auto]
            0 <= i < cells.prior_cells.len() ==> cells.prior_cells[i].accepts_input(
                cells.prior_take_caps@[i],
                cells.initial_permits@,
                store.id(),
            ),
    ensures
        result.1@.task_id() == task_id,
        result.1@.outputs() == cell_ids(cells.next_cells@),
        result.0 == body.semantics(
            store.values_at(auth_ids@, declared_versions(obj_versions@)),
        ).result,
        committed(
            *store,
            auth_ids@,
            declared_versions(obj_versions@),
            |state| body.semantics(state),
        ),
{
    let Tracked(authority_handles) = authority_handles;
    let TaskCells {
        prior_cells,
        next_cells,
        prior_take_caps: Tracked(mut take_caps),
        initial_permits: Tracked(mut initial_permits),
        next_publish_caps: Tracked(publish_caps),
    } = cells;

    // Acquire permits in reverse order, then prepend each to preserve task order.
    let tracked mut prior_permits = Seq::<Permit>::tracked_empty();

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
                    store.id(),
                ),
            // Dependency slots stay fixed while their permits are acquired.
            forall|k: int|
                #![trigger prior_cells@[k].slot()]
                0 <= k < prior_cells.len() ==> prior_cells@[k].slot() == obj_versions@[k],
            // Collected permits cover the suffix in task order.
            forall|k: int|
                #![auto]
                0 <= k < prior_permits.len() ==> permit_for(
                    prior_permits[k],
                    obj_versions@[remaining as int + k],
                    prior_cells@[remaining as int + k].auth_id(),
                ),
            holds_all(store.id(), prior_permits),
        decreases remaining,
    {
        let tracked cap = take_caps.tracked_pop();
        let Tracked(permit) = match &prior_cells[remaining - 1] {
            PriorCell::Initial(ids) => {
                let tracked permit = initial_permits.tracked_remove(ids@.0);
                Tracked(permit)
            },
            PriorCell::Predecessor(cell) => cell.wait_and_take(
                Tracked(cap.tracked_unwrap()),
            ).await ,
        };
        proof {
            assert((permit.obj, permit.version()) == prior_cells@[remaining - 1].slot());
            assert forall|k: int|
                #![auto]
                0 <= k < remaining - 1 implies prior_cells@[k].accepts_input(
                take_caps[k],
                initial_permits,
                store.id(),
            ) by {
                assert(prior_cells@[k].slot().0 != prior_cells@[remaining - 1].slot().0);
            }
            prior_permits.tracked_insert(0, permit);
        }
        remaining -= 1;
    }

    // Hold all permits while the body reads and returns its writes.

    let ghost versions = declared_versions(obj_versions@);
    let mut view = TaskStore::new(
        &*store,
        &obj_versions,
        Tracked(&prior_permits),
        auth_ids,
        Ghost(versions),
    );
    let (value, write_data) = body.run(&mut view);
    // `run` borrows the view mutably, so check again that it reads only declared objects.
    if !writes_within_access(view.access(), &obj_versions) {
        reject_access();
    }
    if !writes_within_access(&write_data, &obj_versions) {
        reject_access();
    }
    let permits = PermitList { len: obj_versions.len(), permits: Tracked(prior_permits) };
    proof {
        assert forall|i: int|
            #![trigger permits.view()[i].obj]
            #![trigger obj_versions@[i].0]
            0 <= i < obj_versions.len() implies permits.view()[i].obj == obj_versions@[i].0 by {}
        assert(permits.objs() =~= objs_of(obj_versions@));
    }
    let committed = commit_effects(
        &*store,
        task_id,
        &write_data,
        Tracked(&authority_handles),
        permits,
    );

    proof {
        let inputs = store.values_at(auth_ids@, versions);
        // Reads stay within the declared objects, so those objects determine the output.
        assert(reads_determine_output(|state| body.semantics(state), inputs, versions.dom()));
        // At each declared object's next version, the store holds the writes applied to the inputs.
        let after = store.values_at(auth_ids@, versions.map_values(|v: SeqNum| v.next_spec()));
        assert forall|obj: ObjId|
            #![trigger after.contains_key(obj)]
            after.get(obj) == apply_writes(inputs, write_data@).get(obj) by {
            lemma_apply_writes_get(inputs, write_data@, obj);
        }
        assert(after == apply_writes(inputs, write_data@));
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
