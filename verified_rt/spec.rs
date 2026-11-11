//! Authority state, with the views used by runtime refinement.
#![deny(unsafe_code)]
use std::sync::Arc;

use super::task::TaskHandle;
use super::vdc::{version_after, Vdc, VdcState};
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit};
use crate::framework::spec::sequential::Transaction;
use crate::framework::spec::task::Task;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::imap::{group_imap_lemmas, IMap};
use vstd::iset::{group_iset_lemmas, ISet};
use vstd::prelude::*;

verus! {

/// Shared authority handles selected during task registration.
pub tracked struct Authorities {
    pub tracked handles: IMap<ObjId, Arc<ObjInvariant>>,
}

/// The controller and the setup authorities agree with the run's history, on the run's store.
pub(crate) open spec fn agrees(
    vdc: Vdc,
    st: VdcState,
    authorities: Authorities,
    instance_id: int,
) -> bool {
    &&& vdc.cells_match(st, instance_id)
    &&& vdc.allocations_wf(st)
    &&& forall|obj: ObjId| #[trigger]
        st.auth_ids().contains_key(obj) ==> authorities.handles.contains_key(obj)
            && authorities.handles[obj].constant() == (obj, st.auth_ids()[obj])
}

/// The state after the first `p` logged tasks: each object's value at the version they leave.
pub open spec fn state_after<S: CommitStore>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    log: Seq<Transaction>,
    p: int,
) -> IMap<ObjId, S::Value> {
    let versions = IMap::new(
        |obj: ObjId| auth_ids.contains_key(obj),
        |obj: ObjId| version_after(log, p, obj),
    );
    store.values_at(auth_ids, versions)
}

/// The tasks the handles hold, in order.
pub open spec fn tasks_of<S: CommitStore, T: Task<S::Value>>(handles: Seq<TaskHandle<S, T>>) -> Seq<T> {
    handles.map_values(|h: TaskHandle<S, T>| h.task())
}

impl Authorities {
    /// Create a fresh authority and its initial permit for each object.
    pub proof fn new(objects: ISet<ObjId>) -> (tracked result: (Self, IMap<ObjId, Permit>))
        requires
            objects.finite(),
        ensures
            result.0.handles.dom() == objects,
            result.1.dom() == objects,
            forall|obj: ObjId| #[trigger]
                result.1.contains_key(obj) ==> {
                    &&& result.0.handles[obj].constant() == (obj, result.1[obj].auth_id)
                    &&& result.1[obj].obj == obj
                    &&& result.1[obj].version().value == INITIAL_VERSION
                    &&& result.1[obj].wf()
                },
        decreases objects.len(),
    {
        broadcast use group_imap_lemmas;
        broadcast use group_iset_lemmas;

        if objects.len() == 0 {
            (Self { handles: IMap::tracked_empty() }, IMap::tracked_empty())
        } else {
            let obj = objects.choose();
            let tracked (mut authorities, mut permits) = Self::new(objects.remove(obj));
            let tracked (inv, permit) = init_obj_invariant(
                obj,
                SeqNum { value: INITIAL_VERSION },
                obj.id as int,
            );
            authorities.handles.tracked_insert(obj, Arc::new(inv));
            permits.tracked_insert(obj, permit);
            (authorities, permits)
        }
    }
}

} // verus!
