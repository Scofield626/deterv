//! The remote runtime allocates local cells, requesting inputs from their producing proxies.
use super::{has_initial_permits, Forwarded, Proxy, Request};
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::authority_cell::PriorCell;
use crate::verified_rt::vdc::{task_spec_well_formed, TaskCells};
use crate::verified_rt::{DeterRt, DeterRtModel, PreparedTask, TaskSpec};
use vstd::prelude::*;

verus! {

impl<S: CommitStore> DeterRtModel<S> for Proxy<S> {
    type Request = Forwarded;

    open spec fn wf(&self) -> bool {
        Proxy::wf(self)
    }

    open spec fn store_view(&self) -> StoreHandle<S, ReadWrite> {
        Proxy::store_view(self)
    }

    open spec fn auth_ids(&self) -> IMap<ObjId, AuthorityId> {
        Proxy::auth_ids(self)
    }

    open spec fn task_id(request: Forwarded) -> TaskId {
        request.task_id
    }

    open spec fn accepts(&self, spec: TaskSpec, request: Forwarded) -> bool {
        has_initial_permits(spec.view(), request.initial@, self.auth_ids())
    }
}

impl<S: CommitStore> DeterRt<S> for Proxy<S> {
    fn prepare(&mut self, spec: TaskSpec, request: Forwarded) -> (prepared: Option<
        PreparedTask<S>,
    >) {
        let Forwarded { task_id, hints, initial } = request;
        // `update_with_fetched` writes with this task id.
        if task_id == TaskId::MAX {
            return None;
        }
        proof {
            use_type_invariant(&spec);
        }
        let inputs = spec.as_vec();
        let mut cells = TaskCells {
            prior_cells: Vec::new(),
            next_cells: Vec::new(),
            prior_take_caps: Tracked(Seq::tracked_empty()),
            initial_permits: initial,
            next_publish_caps: Tracked(Seq::tracked_empty()),
        };
        let ghost mut ids = IMap::<ObjKey, InstanceId>::empty();
        for i in 0..inputs.len()
            invariant
                task_spec_well_formed(inputs@),
                self.wf(),
                has_initial_permits(inputs@, initial@, self.auth_ids@),
                cells.matches(inputs@.take(i as int), self.auth_ids@, ids, self.store.id()),
        {
            let (obj, version) = inputs[i];
            if version.value == INITIAL_VERSION {
                cells.prior_cells.push(PriorCell::Initial(Ghost((obj, self.auth_ids@[obj]))));
                proof {
                    cells.prior_take_caps.borrow_mut().tracked_push(None);
                }
            } else {
                let Some((cell, Tracked(cap))) = self.slots.claim_take(
                    (obj, version),
                    self.auth_ids,
                    Ghost(self.store.id()),
                ) else {
                    return None;
                };
                if let Some(Some(to)) = hints.get(i) {
                    if *to < self.requests.len() {
                        self.requests[*to].send(Request { obj, version, from: self.id });
                    }
                }
                proof {
                    ids = ids.insert((obj, version), cell.inst_id());
                    cells.prior_take_caps.borrow_mut().tracked_push(Some(cap));
                }
                cells.prior_cells.push(PriorCell::Predecessor(cell));
            }
            let Some((cell, Tracked(cap))) = self.slots.claim_publish(
                (obj, version.next_exec()),
                self.auth_ids,
                Ghost(self.store.id()),
            ) else {
                return None;
            };
            cells.next_cells.push(cell);
            proof {
                cells.next_publish_caps.borrow_mut().tracked_push(cap);
            }
        }
        Some(
            PreparedTask::new(
                self.store.clone(),
                task_id,
                spec,
                cells,
                Tracked(self.authorities.borrow()),
                self.auth_ids,
                Ghost(ids),
            ),
        )
    }
}

} // verus!
