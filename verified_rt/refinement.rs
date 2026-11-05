//! Connect completed registration history and terminal permits to sequential execution,
//! and joined tasks' committed writes to sequential task values.
use super::spec::{state_after, TerminalPermits};
use super::task::TaskHandle;
use super::vdc::{input_versions, VdcState};
use crate::framework::gsm;
use crate::framework::proof::sequential::{
    lemma_access_count_take, lemma_seq_exec_version_is_access_count,
    lemma_sequential_execution_executed_tasks,
};
use crate::framework::proof::task::{lemma_apply_writes_get, lemma_task_value_refinement};
use crate::framework::spec::sequential::{
    access_count, log_task_ids, sequential_execution, Transaction,
};
use crate::framework::spec::task::{
    apply_writes, execution_outputs, sequential_outputs, task_semantics, values_after, Task,
    TaskExecution,
};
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
        broadcast use group_imap_lemmas;

        let log = self.log();
        let head = terminal_permits.head();
        let model = sequential_execution(log).object_versions;
        lemma_sequential_execution_executed_tasks(log);
        assert forall|obj: ObjId| #[trigger]
            head.contains_key(obj) == model.contains_key(obj) && (head.contains_key(obj)
                ==> head[obj] == model[obj]) by {
            lemma_seq_exec_version_is_access_count(log, obj);
        }
        assert(head =~= model);
        assert(gsm::head(terminal_permits.terminal_objects()) =~= head);
    }
}

/// The tasks the handles hold, in order.
pub open spec fn tasks_of<S: CommitStore, T: Task<S::Value>>(handles: Seq<TaskHandle<S, T>>) -> Seq<T> {
    handles.map_values(|h: TaskHandle<S, T>| h.task())
}

/// The execution each handle certifies: its inputs, its declared objects as its reads, and its
/// task's output on those inputs.
pub open spec fn executions_of<S: CommitStore, T: Task<S::Value>>(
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
            execution_outputs(executions_of(handles).take(p)),
        ),
    decreases p,
{
    let records = executions_of(handles);
    if p > 0 {
        let q = p - 1;
        lemma_log_values(store, auth_ids, log, handles, q);
        let writes = records[q].output.writes;
        let before = state_after(store, auth_ids, log, q);
        assert(execution_outputs(records.take(p)).drop_last() =~= execution_outputs(
            records.take(q),
        ));
        assert(log.take(p).drop_last() =~= log.take(q));
        // The task at `q` changes only its declared objects, each to its committed value.
        let after = state_after(store, auth_ids, log, p);
        assert forall|obj: ObjId|
            #![trigger after.contains_key(obj)]
            after.get(obj) == apply_writes(before, writes).get(obj) by {
            lemma_apply_writes_get(before, writes, obj);
            lemma_apply_writes_get(records[q].inputs, writes, obj);
            lemma_access_count_take(log, p, obj);
        }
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
            let outputs = execution_outputs(executions_of(handles));
            &&& outputs == sequential_outputs(initial, task_semantics(tasks_of(handles)))
            &&& state_after(store, auth_ids, log, log.len() as int) == values_after(
                initial,
                outputs,
            )
        }),
{
    let initial = state_after(store, auth_ids, log, 0);
    let records = executions_of(handles);
    // After each log prefix, the store holds the values its outputs leave.
    assert forall|i: int| 0 <= i <= records.len() implies values_after(
        initial,
        #[trigger] execution_outputs(records.take(i)),
    ) == state_after(store, auth_ids, log, i) by {
        lemma_log_values(store, auth_ids, log, handles, i);
    }
    lemma_task_value_refinement(initial, task_semantics(tasks_of(handles)), records);
    assert(records.take(log.len() as int) =~= records);
}

} // verus!
