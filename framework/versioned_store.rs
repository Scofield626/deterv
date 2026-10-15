#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Verified storage interface for epochs with shared readers and an exclusive committer.
use super::spec::versions::{advance_head, head_version};
use super::store::write_data_objs;
use super::types::*;
use vstd::prelude::*;

verus! {

/// Apply an ordered write sequence; the last write to an object wins.
pub open spec fn apply_writes<V>(values: IMap<ObjId, V>, writes: Seq<(ObjId, V)>) -> IMap<ObjId, V>
    decreases writes.len(),
{
    if writes.len() == 0 {
        values
    } else {
        let last = writes[writes.len() - 1];
        apply_writes(values, writes.drop_last()).insert(last.0, last.1)
    }
}

/// Implementations prove version operations against their concrete storage representation.
/// Unlike `CommitStore`, mutation requires exclusive ownership of the storage.
pub trait VersionedCommitStore: Send + Sync {
    type Value: Send;

    spec fn versions(&self) -> IMap<ObjId, SeqNum>;

    spec fn values(&self) -> IMap<ObjId, Self::Value>;

    fn reset_versions(&mut self)
        ensures
            self.versions() == IMap::<ObjId, SeqNum>::empty(),
            self.values() == old(self).values(),
    ;

    fn read_versioned(&self, object: &ObjId) -> (out: (Option<Self::Value>, u64))
        ensures
            out.1 == head_version(self.versions(), *object).value,
            out.0 == self.values().get(*object),
    ;

    fn version(&self, object: &ObjId) -> (out: u64)
        ensures
            out == head_version(self.versions(), *object).value,
    ;

    fn commit_versioned(
        &mut self,
        task_id: u64,
        writes: &Vec<(ObjId, Self::Value)>,
        access: &Vec<ObjId>,
    )
        requires
            access@.no_duplicates(),
            write_data_objs(writes@).subset_of(access@.to_set().to_iset()),
            forall|o: ObjId| #[trigger]
                access@.contains(o) ==> head_version(old(self).versions(), o).value < MAX_VERSION,
        ensures
            self.versions() == advance_head(old(self).versions(), access@.to_set().to_iset()),
            self.values() == apply_writes(old(self).values(), writes@),
    ;
}

/// One concrete storage read; callers cannot replace its object or version.
pub struct ReadObservation {
    object: ObjId,
    version: SeqNum,
}

impl ReadObservation {
    pub(super) fn new(object: ObjId, version: u64) -> (out: Self)
        ensures
            out.object() == object,
            out.version().value == version,
    {
        Self { object, version: SeqNum { value: version } }
    }

    pub closed spec fn object(&self) -> ObjId {
        self.object
    }

    pub closed spec fn version(&self) -> SeqNum {
        self.version
    }

    pub fn key(&self) -> (object: ObjId)
        ensures
            object == self.object(),
    {
        self.object
    }

    pub fn matches(&self, current: u64) -> (valid: bool)
        ensures
            valid == (self.version().value == current),
    {
        self.version.value == current
    }
}

} // verus!
