//! Authority state, with the views used by runtime refinement.
#![deny(unsafe_code)]
use std::sync::Arc;

use super::vdc::{version_after, Vdc, VdcState};
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit};
use crate::framework::spec::sequential::Transaction;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::imap::{group_imap_lemmas, IMap};
use vstd::iset::group_iset_lemmas;
use vstd::prelude::*;

verus! {

/// Shared authority handles selected during task registration.
pub tracked struct Authorities {
    pub tracked handles: IMap<ObjId, Arc<ObjInvariant>>,
}

impl Authorities {
    pub open spec fn wf(self) -> bool {
        forall|obj: ObjId| #[trigger]
            self.handles.contains_key(obj) ==> self.handles[obj].constant().0 == obj
    }
}

/// The controller and the setup authorities agree with the run's history.
pub(crate) open spec fn agrees(vdc: Vdc, st: VdcState, authorities: Authorities) -> bool {
    &&& vdc.cells_match(st)
    &&& vdc.allocations_wf(st)
    &&& authorities.wf()
    &&& forall|obj: ObjId| #[trigger]
        st.auth_ids().contains_key(obj) ==> authorities.handles.contains_key(obj)
            && st.auth_ids()[obj] == authorities.handles[obj].constant().1
}

/// Each object's version after the first `p` logged tasks.
pub open spec fn log_versions(auth_ids: IMap<ObjId, AuthorityId>, log: Seq<Transaction>, p: int) -> IMap<
    ObjId,
    SeqNum,
> {
    IMap::new(|obj: ObjId| auth_ids.contains_key(obj), |obj: ObjId| version_after(log, p, obj))
}

/// The state after the first `p` logged tasks: each object's value at the version they leave.
pub open spec fn state_after<S: CommitStore>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    log: Seq<Transaction>,
    p: int,
) -> IMap<ObjId, S::Value> {
    store.values_at(auth_ids, log_versions(auth_ids, log, p))
}

impl Authorities {
    /// Create shared authority handles and the initial permits for controller registration.
    pub proof fn new(init_head: IMap<ObjId, SeqNum>) -> (tracked result: (
        Self,
        IMap<ObjId, Permit>,
    ))
        requires
            init_head.dom().finite(),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
        ensures
            result.0.wf(),
            result.0.handles.dom() == init_head.dom(),
            result.1.dom() == init_head.dom(),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> result.0.handles.contains_key(obj)
                    && result.1.contains_key(obj) && result.0.handles[obj].constant().0 == obj
                    && result.0.handles[obj].constant().1 == result.1[obj].auth_id
                    && result.1[obj].obj == obj && result.1[obj].version() == init_head[obj]
                    && result.1[obj].wf(),
        decreases init_head.len(),
    {
        broadcast use group_imap_lemmas;
        broadcast use group_iset_lemmas;

        if init_head.len() == 0 {
            (Self { handles: IMap::tracked_empty() }, IMap::tracked_empty())
        } else {
            let obj = init_head.dom().choose();
            let version = init_head[obj];
            let rest = init_head.remove(obj);
            init_head.lemma_remove_key_len(obj);
            let tracked (mut authorities, mut permits) = Self::new(rest);
            let tracked (inv, permit) = init_obj_invariant(obj, version, obj.id as int);
            let tracked handle = Arc::new(inv);
            authorities.handles.tracked_insert(obj, handle);
            permits.tracked_insert(obj, permit);
            assert forall|o: ObjId|
                #![auto]
                init_head.contains_key(o) implies authorities.handles.contains_key(o)
                && permits.contains_key(o) && authorities.handles[o].constant().0 == o
                && authorities.handles[o].constant().1 == permits[o].auth_id && permits[o].obj == o
                && permits[o].version() == init_head[o] && permits[o].wf() by {
                if o != obj {
                    assert(rest.contains_key(o));
                    assert(rest[o] == init_head[o]);
                }
            }
            (authorities, permits)
        }
    }
}

} // verus!
