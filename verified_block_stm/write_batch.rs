//! Prepare per-key publication without changing the ordered batch used by the commit boundary.
use crate::framework::store::write_data_objs;
use crate::framework::types::ObjId;
use std::collections::{BTreeMap, BTreeSet};
use vstd::prelude::*;

verus! {

/// Each later occurrence replaces the earlier value for that key.
pub open spec fn fold<V>(writes: Seq<(ObjId, V)>) -> Map<u64, V>
    decreases writes.len(),
{
    if writes.len() == 0 {
        Map::empty()
    } else {
        fold(writes.drop_last()).insert(writes.last().0.id, writes.last().1)
    }
}

/// Publication and the framework's commit boundary refer to the same set of objects.
pub proof fn fold_keys<V>(writes: Seq<(ObjId, V)>)
    ensures
        forall|obj: ObjId| #[trigger]
            fold(writes).contains_key(obj.id) <==> write_data_objs(writes).contains(obj),
    decreases writes.len(),
{
    if writes.len() > 0 {
        fold_keys(writes.drop_last());
        assert forall|obj: ObjId| #[trigger]
            fold(writes).contains_key(obj.id) <==> write_data_objs(writes).contains(obj) by {
            assert(fold(writes.drop_last()).contains_key(obj.id) <==> write_data_objs(
                writes.drop_last(),
            ).contains(obj));
            if writes.last().0 == obj {
                assert(writes[writes.len() - 1].0 == obj);
            }
            if write_data_objs(writes).contains(obj) {
                let i = choose|i: int| 0 <= i < writes.len() && #[trigger] writes[i].0 == obj;
                if i < writes.len() - 1 {
                    assert(writes.drop_last()[i].0 == obj);
                }
            } else if write_data_objs(writes.drop_last()).contains(obj) {
                let i = choose|i: int|
                    0 <= i < writes.len() - 1 && #[trigger] writes.drop_last()[i].0 == obj;
                assert(writes[i].0 == obj);
            }
        }
    }
}

/// Return final values, obsolete keys, and whether any key is newly written.
/// Values borrow the original batch, which remains intact for ordered application.
pub fn prepare<'a, V>(previous: &Vec<(ObjId, V)>, writes: &'a Vec<(ObjId, V)>) -> (result: (
    BTreeMap<u64, &'a V>,
    BTreeSet<u64>,
    bool,
))
    ensures
        result.0@.dom() == fold(writes@).dom(),
        forall|key: u64|
            result.0@.contains_key(key) ==> *#[trigger] result.0@[key] == fold(writes@)[key],
        result.1@ == fold(previous@).dom().difference(fold(writes@).dom()),
        result.2 == !fold(writes@).dom().subset_of(fold(previous@).dom()),
        forall|obj: ObjId| #[trigger]
            result.0@.contains_key(obj.id) <==> write_data_objs(writes@).contains(obj),
{
    let mut obsolete = BTreeSet::new();
    let mut i = 0;
    while i < previous.len()
        invariant
            i <= previous.len(),
            obsolete@ == fold(previous@.take(i as int)).dom(),
        decreases previous.len() - i,
    {
        obsolete.insert(previous[i].0.id);
        proof {
            assert(previous@.take(i + 1).drop_last() == previous@.take(i as int));
        }
        i += 1;
    }
    assert(previous@.take(previous.len() as int) == previous@);
    let ghost old_keys = obsolete@;
    let mut values: BTreeMap<u64, &V> = BTreeMap::new();
    let mut added = false;
    let mut i = 0;
    while i < writes.len()
        invariant
            i <= writes.len(),
            old_keys == fold(previous@).dom(),
            values@.dom() == fold(writes@.take(i as int)).dom(),
            forall|key: u64|
                values@.contains_key(key) ==> *#[trigger] values@[key] == fold(
                    writes@.take(i as int),
                )[key],
            obsolete@ == old_keys.difference(values@.dom()),
            added == !values@.dom().subset_of(old_keys),
        decreases writes.len() - i,
    {
        let key = writes[i].0.id;
        if !values.contains_key(&key) {
            if !obsolete.remove(&key) {
                added = true;
            }
        }
        values.insert(key, &writes[i].1);
        proof {
            assert(writes@.take(i + 1).drop_last() == writes@.take(i as int));
        }
        i += 1;
    }
    proof {
        assert(writes@.take(writes.len() as int) == writes@);
        fold_keys(writes@);
    }
    (values, obsolete, added)
}

} // verus!
