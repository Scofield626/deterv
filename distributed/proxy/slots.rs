//! The slot table of one store instance: one cell per (object, version), created by whoever
//! touches the slot first, with the capabilities that nobody has claimed.
use crate::framework::types::*;
use crate::verified_rt::authority_cell::AuthorityCell;
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use std::collections::HashMap;
use std::sync::Arc;
use vstd::imap::IMap;
use vstd::prelude::*;

verus! {

/// A slot's cell and its unclaimed capabilities.
struct Entry {
    cell: Arc<AuthorityCell>,
    publish: Option<Tracked<AuthorityProtocol::publish_cap>>,
    take: Option<Tracked<AuthorityProtocol::take_cap>>,
}

impl Entry {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.publish matches Some(cap) ==> cap@.instance_id() == self.cell.inst_id()
        &&& self.take matches Some(cap) ==> cap@.instance_id() == self.cell.inst_id()
            && cap@.value()
    }
}

pub struct SlotTable {
    map: HashMap<ObjKey, Entry>,
}

/// `cell` is the slot's cell at the instance, under the object's authority.
pub open spec fn cell_of(
    cell: AuthorityCell,
    slot: ObjKey,
    auth_ids: IMap<ObjId, AuthorityId>,
    instance_id: int,
) -> bool {
    &&& cell.slot() == slot
    &&& cell.auth_id() == auth_ids[slot.0]
    &&& cell.instance_id() == instance_id
}

impl SlotTable {
    pub closed spec fn cells(&self) -> Map<ObjKey, Arc<AuthorityCell>> {
        self.map@.map_values(|entry: Entry| entry.cell)
    }

    /// Each entry is the cell of its key.
    pub open spec fn wf(&self, auth_ids: IMap<ObjId, AuthorityId>, instance_id: int) -> bool {
        forall|slot: ObjKey| #[trigger]
            self.cells().contains_key(slot) ==> cell_of(
                *self.cells()[slot],
                slot,
                auth_ids,
                instance_id,
            )
    }

    pub fn new() -> (table: Self)
        ensures
            table.cells() == Map::empty(),
    {
        SlotTable { map: HashMap::new() }
    }

    /// Remove the slot's entry, creating it on first touch.
    fn touch(
        &mut self,
        slot: ObjKey,
        auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
        instance_id: Ghost<int>,
    ) -> (entry: Entry)
        requires
            old(self).wf(auth_ids@, instance_id@),
        ensures
            final(self).cells() == old(self).cells().remove(slot),
            old(self).cells().contains_key(slot) ==> entry.cell == old(self).cells()[slot],
            cell_of(*entry.cell, slot, auth_ids@, instance_id@),
    {
        proof {
            // Trust the derived `Hash`, `Eq`, and `Clone` of `ObjId` and `SeqNum`.
            assume(vstd::std_specs::hash::obeys_key_model::<ObjKey>());
        }
        match self.map.remove(&slot) {
            Some(entry) => entry,
            None => {
                let (cell, publish, take) = AuthorityCell::new(
                    slot.0,
                    slot.1,
                    Ghost(auth_ids@[slot.0]),
                    instance_id,
                );
                Entry { cell: Arc::new(cell), publish: Some(publish), take: Some(take) }
            },
        }
    }

    /// Put the touched entry back.
    fn put(&mut self, slot: ObjKey, entry: Entry)
        ensures
            final(self).cells() == old(self).cells().insert(slot, entry.cell),
    {
        proof {
            assume(vstd::std_specs::hash::obeys_key_model::<ObjKey>());
        }
        self.map.insert(slot, entry);
    }

    /// Claim the take capability of the slot's cell; a second claim gets nothing.
    /// A slot keeps its cell.
    pub fn claim_take(
        &mut self,
        slot: ObjKey,
        auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
        instance_id: Ghost<int>,
    ) -> (claimed: Option<(Arc<AuthorityCell>, Tracked<AuthorityProtocol::take_cap>)>)
        requires
            old(self).wf(auth_ids@, instance_id@),
        ensures
            final(self).wf(auth_ids@, instance_id@),
            old(self).cells().submap_of(final(self).cells()),
            claimed matches Some((cell, cap)) ==> final(self).cells().contains_pair(slot, cell)
                && cap@.instance_id() == cell.inst_id() && cap@.value(),
    {
        let entry = self.touch(slot, auth_ids, instance_id);
        proof {
            use_type_invariant(&entry);
        }
        let Entry { cell, publish, take } = entry;
        self.put(slot, Entry { cell: cell.clone(), publish, take: None });
        Some((cell, take?))
    }

    /// Claim the publish capability of the slot's cell; a second claim gets nothing.
    pub fn claim_publish(
        &mut self,
        slot: ObjKey,
        auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
        instance_id: Ghost<int>,
    ) -> (claimed: Option<(Arc<AuthorityCell>, Tracked<AuthorityProtocol::publish_cap>)>)
        requires
            old(self).wf(auth_ids@, instance_id@),
        ensures
            final(self).wf(auth_ids@, instance_id@),
            old(self).cells().submap_of(final(self).cells()),
            claimed matches Some((cell, cap)) ==> final(self).cells().contains_pair(slot, cell)
                && cap@.instance_id() == cell.inst_id(),
    {
        let entry = self.touch(slot, auth_ids, instance_id);
        proof {
            use_type_invariant(&entry);
        }
        let Entry { cell, publish, take } = entry;
        self.put(slot, Entry { cell: cell.clone(), publish: None, take });
        Some((cell, publish?))
    }
}

} // verus!
