#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Per-key updates under exclusive access to the version map.
use super::reads::Entry;
use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {

/// Replace one writer's entry and clear its estimate flag.
/// The caller must establish incarnation ownership and exclude pre-writes.
pub fn publish<V>(writes: &mut BTreeMap<u32, Entry<V>>, writer: u32, incarnation: u32, value: V)
    requires
        old(writes)@.contains_key(writer) ==> old(writes)@[writer].incarnation < incarnation,
    ensures
        writes@ == old(writes)@.insert(writer, Entry { incarnation, value, estimate: false }),
{
    writes.insert(writer, Entry { incarnation, value, estimate: false });
}

/// Preserve the published incarnation and value while marking the entry unresolved.
/// This exclusive update does not specify the imported atomic estimate flag.
pub fn mark_estimate<V>(writes: &mut BTreeMap<u32, Entry<V>>, writer: u32)
    requires
        old(writes)@.contains_key(writer),
    ensures
        writes@ == old(writes)@.insert(writer, Entry { estimate: true, ..old(writes)@[writer] }),
{
    let entry = writes.get_mut(&writer).unwrap();
    entry.estimate = true;
}

/// Removing an obsolete write exposes the next earlier entry on a subsequent read.
pub fn remove<V>(writes: &mut BTreeMap<u32, Entry<V>>, writer: u32)
    requires
        old(writes)@.contains_key(writer),
    ensures
        writes@ == old(writes)@.remove(writer),
{
    writes.remove(&writer);
}

} // verus!
