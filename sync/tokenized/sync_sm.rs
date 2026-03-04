// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Tokenized state machine for ghost-state management.
//!
//! `CommitSM` maintains `head` (per-object versions) and `completed_tasks`
//! as tokenized fields, providing linear token management as an alternative
//! to plain `tracked` structs.
use crate::framework::boundary::advance_head;
use crate::framework::types::*;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;
use vstd::state_machine_internal::*;

verus! {

tokenized_state_machine!(
    CommitSM {
        fields {
            #[sharding(variable)]
            pub head: Map<ObjId, SeqNum>,

            #[sharding(variable)]
            pub completed_tasks: Set<TaskId>,
        }

        init!{
            initialize(init_head: Map<ObjId, SeqNum>) {
                init head = init_head;
                init completed_tasks = Set::empty();
            }
        }

        transition!{
            commit(task_id: TaskId, writes: Set<ObjId>) {
                require(!pre.completed_tasks.contains(task_id));
                require(forall|obj: ObjId| writes.contains(obj) ==> pre.head.contains_key(obj));
                update head = advance_head(pre.head, writes);
                update completed_tasks = pre.completed_tasks.insert(task_id);
            }
        }
    }
);

} // verus!
