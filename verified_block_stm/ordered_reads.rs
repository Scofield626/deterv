#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Narrow standard-library contracts for the BTreeMap range operations missing from vstd.
use std::collections::{btree_map::Range, BTreeMap};
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(K)]
#[verifier::accept_recursive_types(V)]
pub struct ExRange<'a, K, V>(Range<'a, K, V>);

/// Remaining entries in ascending key order.
pub uninterp spec fn entries<V>(range: Range<u32, V>) -> Seq<(u32, V)>;

#[verifier::external_body]
pub fn before<'a, V>(map: &'a BTreeMap<u32, V>, upper: u32) -> (range: Range<'a, u32, V>)
    ensures
        forall|i: int|
            0 <= i < entries(range).len() ==> {
                &&& map@.contains_key(#[trigger] entries(range)[i].0)
                &&& entries(range)[i].0 < upper
                &&& entries(range)[i].1 == map@[entries(range)[i].0]
            },
        forall|key: u32|
            map@.contains_key(key) && key < upper ==> exists|i: int|
                0 <= i < entries(range).len() && #[trigger] entries(range)[i].0 == key,
        forall|i: int, j: int|
            0 <= i < j < entries(range).len() ==> #[trigger] entries(range)[i].0
                < #[trigger] entries(range)[j].0,
{
    map.range(std::ops::RangeTo { end: upper })
}

#[verifier::external_body]
pub fn last<'a, V>(range: &mut Range<'a, u32, V>) -> (result: Option<(&'a u32, &'a V)>)
    ensures
        match result {
            None => entries(*old(range)).len() == 0 && entries(*range) == entries(*old(range)),
            Some((key, value)) => {
                &&& entries(*old(range)).len() > 0
                &&& (*key, *value) == entries(*old(range)).last()
                &&& entries(*range) == entries(*old(range)).drop_last()
            },
        },
{
    range.next_back()
}

} // verus!
