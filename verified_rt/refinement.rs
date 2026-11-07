//! Connect completed registration history and terminal permits to sequential execution,
//! and joined tasks' committed writes to sequential task values.
use super::spec::{log_versions, state_after, TerminalPermits};
use super::task::TaskHandle;
use super::vdc::{input_versions, lemma_version_step, VdcState};
use crate::framework::gsm;
use crate::framework::proof::refinement::{
    head_matches_access_counts, lemma_runtime_refines_sequential,
};
use crate::framework::proof::sequential::lemma_sequential_execution_well_formed;
use crate::framework::proof::task::{
    lemma_apply_writes_get, lemma_get_ext, lemma_task_value_refinement, lemma_values_at_get,
};
use crate::framework::spec::sequential::{
    access_count, log_task_ids, log_well_formed, sequential_execution, ExecutionState, Transaction,
};
use crate::framework::spec::task::{
    apply_writes, execution_outputs, reads_determine_output, sequential_outputs, task_semantics,
    values_after, values_agree_on, Task, TaskExecution,
};
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::imap::group_imap_lemmas;
use vstd::prelude::*;

verus! {

impl VdcState {
    /// Counts follow from registration history; completion requires successful joins.
    pub proof fn finish(tracked &self, tracked terminal_permits: &TerminalPermits)
        requires
            self.wf(),
            self.is_closed(),
            self.completed() == log_task_ids(self.log()),
            self.claimed_terminal_objects() == self.registered().dom(),
            self.terminal_matches(*terminal_permits),
        ensures
            self.final_state(*terminal_permits) == sequential_execution(self.log()),
            gsm::well_formed(terminal_permits.terminal_objects()),
            gsm::head(terminal_permits.terminal_objects()) == sequential_execution(
                self.log(),
            ).object_versions,
    {
        lemma_sequential_execution_well_formed(self.log());
        assert(self.final_state(*terminal_permits).well_formed()) by {
            assert forall|obj: ObjId| #[trigger]
                terminal_permits.head().contains_key(obj) implies terminal_permits.head()[obj].value
                > INITIAL_VERSION by {
                assert(self.registered().contains_key(obj));
                assert(access_count(self.log(), obj) > 0);
            }
        }
        lemma_terminal_permits_refine_sequential(terminal_permits, self.completed(), self.log());
        assert(gsm::head(terminal_permits.terminal_objects()) =~= terminal_permits.head());
    }
}

/// Algebraic bridge used by `VdcState::finish` after its owned history,
/// successful joins, and terminal permission collection have established these premises.
/// This helper is not a standalone runtime-to-log theorem.
pub(crate) proof fn lemma_terminal_permits_refine_sequential(
    tracked terminal_permits: &TerminalPermits,
    completed_tasks: ISet<TaskId>,
    log: Seq<Transaction>,
)
    requires
        terminal_permits.wf(),
        log_well_formed(log),
        completed_tasks == log_task_ids(log),
        sequential_execution(log).well_formed(),
        (ExecutionState {
            object_versions: terminal_permits.head(),
            executed_tasks: completed_tasks,
        }).well_formed(),
        forall|obj: ObjId| #![auto] INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
        // Established by the controller history and terminal permission collection:
        forall|obj: ObjId|
            #![auto]
            terminal_permits.permits.contains_key(obj)
                ==> terminal_permits.permits[obj].version().value == INITIAL_VERSION + access_count(
                log,
                obj,
            ),
        // Coverage of every accessed object:
        forall|obj: ObjId|
            #![auto]
            access_count(log, obj) > 0 ==> terminal_permits.permits.contains_key(obj),
    ensures
        (ExecutionState {
            object_versions: terminal_permits.head(),
            executed_tasks: completed_tasks,
        }) == sequential_execution(log),
{
    broadcast use group_imap_lemmas;

    let final_state = ExecutionState {
        object_versions: terminal_permits.head(),
        executed_tasks: completed_tasks,
    };
    assert(head_matches_access_counts(final_state, log)) by {
        assert forall|obj: ObjId|
            #![auto]
            INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION implies head_version(
            final_state.object_versions,
            obj,
        ).value == INITIAL_VERSION + access_count(log, obj) by {
            if terminal_permits.permits.contains_key(obj) {
                assert(final_state.object_versions.contains_key(obj));
                assert(final_state.object_versions[obj] == terminal_permits.permits[obj].version());
            } else {
                // coverage contrapositive: no permit ==> access_count == 0
                assert(access_count(log, obj) == 0);
                assert(!final_state.object_versions.contains_key(obj));
            }
        }
    }
    lemma_runtime_refines_sequential(final_state, log);
}

/// Each handle's task, in handle order.
pub open spec fn handle_tasks<S: CommitStore, T: Task<S::Value>>(handles: Seq<TaskHandle<S, T>>) -> Seq<T> {
    handles.map_values(|h: TaskHandle<S, T>| h.task())
}

/// Each joined task's record: its inputs, its declared objects, and its specification's output.
pub open spec fn handle_executions<S: CommitStore, T: Task<S::Value>>(
    handles: Seq<TaskHandle<S, T>>,
) -> Seq<TaskExecution<S::Value, T::Output>> {
    handles.map_values(
        |h: TaskHandle<S, T>|
            TaskExecution {
                inputs: h.inputs(),
                reads: h.versions().dom(),
                output: h.task().semantics(h.inputs()),
            },
    )
}

/// The handles of the logged tasks, in log order, each committed to `store` at its log versions.
pub open spec fn committed_log<S: CommitStore, T: Task<S::Value>>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    log: Seq<Transaction>,
    handles: Seq<TaskHandle<S, T>>,
) -> bool {
    &&& handles.len() == log.len()
    &&& forall|obj: ObjId| #![trigger access_count(log, obj)]
        INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION
    &&& forall|i: int|
        0 <= i < handles.len() ==> {
            let h = #[trigger] handles[i];
            &&& h.store() == store
            &&& h.auth_ids() == auth_ids
            &&& h.versions() == input_versions(log, i)
            &&& h.versions().dom().subset_of(auth_ids.dom())
            &&& h.committed()
        }
}

/// After the first `p` logged tasks, the store holds what their writes leave, in log order.
proof fn lemma_log_values<S: CommitStore, T: Task<S::Value>>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    log: Seq<Transaction>,
    handles: Seq<TaskHandle<S, T>>,
    p: int,
)
    requires
        committed_log(store, auth_ids, log, handles),
        0 <= p <= log.len(),
    ensures
        state_after(store, auth_ids, log, p) == values_after(
            state_after(store, auth_ids, log, 0),
            execution_outputs(handle_executions(handles).take(p)),
        ),
    decreases p,
{
    let records = handle_executions(handles);
    if p == 0 {
        assert(execution_outputs(records.take(0)) =~= Seq::empty());
    } else {
        let q = p - 1;
        lemma_log_values(store, auth_ids, log, handles, q);
        let h = handles[q];
        let writes = records[q].output.writes;
        let before = state_after(store, auth_ids, log, q);
        let next = advance_head(h.versions(), h.versions().dom());
        let outputs = execution_outputs(records.take(p));
        assert(outputs.drop_last() =~= execution_outputs(records.take(q)));
        assert(outputs.last() == records[q].output);
        // The task at `q` changes only its declared objects, each to its committed value.
        assert forall|obj: ObjId| #[trigger]
            state_after(store, auth_ids, log, p).get(obj) == apply_writes(before, writes).get(
                obj,
            ) by {
            lemma_values_at_get(store, auth_ids, log_versions(auth_ids, log, p), obj);
            lemma_values_at_get(store, auth_ids, log_versions(auth_ids, log, q), obj);
            lemma_values_at_get(store, auth_ids, h.versions(), obj);
            lemma_values_at_get(store, auth_ids, next, obj);
            lemma_apply_writes_get(before, writes, obj);
            lemma_apply_writes_get(h.inputs(), writes, obj);
            if auth_ids.contains_key(obj) {
                lemma_version_step(log, q, obj);
            }
            assert(store.values_at(auth_ids, next).get(obj) == apply_writes(h.inputs(), writes).get(
                obj,
            ));
        }
        lemma_get_ext(state_after(store, auth_ids, log, p), apply_writes(before, writes));
    }
}

/// Joined tasks produce the sequential outputs of their specifications in log order,
/// and the store holds the values those outputs leave.
pub proof fn lemma_serial_values<S: CommitStore, T: Task<S::Value>>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    log: Seq<Transaction>,
    handles: Seq<TaskHandle<S, T>>,
)
    requires
        committed_log(store, auth_ids, log, handles),
    ensures
        ({
            let initial = state_after(store, auth_ids, log, 0);
            let outputs = execution_outputs(handle_executions(handles));
            &&& outputs == sequential_outputs(initial, task_semantics(handle_tasks(handles)))
            &&& state_after(store, auth_ids, log, log.len() as int) == values_after(
                initial,
                outputs,
            )
        }),
{
    let initial = state_after(store, auth_ids, log, 0);
    let records = handle_executions(handles);
    let semantics = task_semantics(handle_tasks(handles));
    // Each task read the values that the earlier tasks left on its declared objects.
    assert forall|i: int| 0 <= i < records.len() implies {
        let record = #[trigger] records[i];
        &&& record.output == semantics[i](record.inputs)
        &&& reads_determine_output(semantics[i], record.inputs, record.reads)
        &&& values_agree_on(
            record.inputs,
            values_after(initial, execution_outputs(records.take(i))),
            record.reads,
        )
    } by {
        lemma_log_values(store, auth_ids, log, handles, i);
        let h = handles[i];
        assert forall|obj: ObjId| #[trigger]
            h.versions().dom().contains(obj) implies h.inputs().get(obj) == state_after(
            store,
            auth_ids,
            log,
            i,
        ).get(obj) by {
            lemma_values_at_get(store, auth_ids, h.versions(), obj);
            lemma_values_at_get(store, auth_ids, log_versions(auth_ids, log, i), obj);
        }
    }
    lemma_task_value_refinement(initial, semantics, records);
    lemma_log_values(store, auth_ids, log, handles, log.len() as int);
    assert(records.take(log.len() as int) =~= records);
}

} // verus!
