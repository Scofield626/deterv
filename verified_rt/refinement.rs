//! Connect completed registration history and terminal permits to sequential execution.
use super::spec::TerminalPermits;
use super::vdc::VdcState;
use crate::framework::gsm;
use crate::framework::proof::refinement::{
    head_matches_access_counts, lemma_runtime_refines_sequential,
};
use crate::framework::proof::sequential::lemma_sequential_execution_well_formed;
use crate::framework::spec::sequential::{
    access_count, log_task_ids, log_well_formed, sequential_execution, ExecutionState, Transaction,
};
use crate::framework::spec::versions::head_version;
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

} // verus!
