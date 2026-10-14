//! Choose the nearest earlier writer, then inspect its estimate flag.
//! This sequential read borrows one key's map and captured block-start value.
//! Shared-map locking and faithful block-start capture are separate obligations.
use super::ordered_reads;
use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {

/// One published incarnation. A tombstone is an ordinary value of V.
pub struct Entry<V> {
    pub incarnation: u32,
    pub value: V,
    pub estimate: bool,
}

/// Origins identify writers, not the framework's committed-access versions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    Initial,
    Published { writer: u32, incarnation: u32 },
}

pub enum Read<'a, V> {
    Value { origin: Origin, value: Option<&'a V> },
    Dependency(u32),
}

pub open spec fn predecessor<V>(writes: Map<u32, Entry<V>>, reader: u32, writer: u32) -> bool {
    &&& writes.contains_key(writer)
    &&& writer < reader
    &&& forall|other: u32| writes.contains_key(other) && other < reader ==> other <= writer
}

impl<'a, V> Read<'a, V> {
    pub open spec fn agrees(
        self,
        writes: Map<u32, Entry<V>>,
        initial: Option<V>,
        reader: u32,
    ) -> bool {
        match self {
            Read::Dependency(writer) => predecessor(writes, reader, writer)
                && writes[writer].estimate,
            Read::Value { origin: Origin::Initial, value } => {
                &&& forall|writer: u32| writes.contains_key(writer) ==> reader <= writer
                &&& match initial {
                    None => value is None,
                    Some(v) => value is Some && *value.unwrap() == v,
                }
            },
            Read::Value { origin: Origin::Published { writer, incarnation }, value } => {
                &&& predecessor(writes, reader, writer)
                &&& !writes[writer].estimate
                &&& incarnation == writes[writer].incarnation
                &&& value is Some
                &&& *value.unwrap() == writes[writer].value
            },
        }
    }
}

/// Inspect the last entry below reader, including estimates; never skip to an older value.
/// Borrowing the value avoids assuming that an arbitrary Clone implementation preserves it.
pub fn read<'a, V>(
    writes: &'a BTreeMap<u32, Entry<V>>,
    initial: &'a Option<V>,
    reader: u32,
) -> (result: Read<'a, V>)
    ensures
        result.agrees(writes@, *initial, reader),
{
    let mut range = ordered_reads::before(writes, reader);
    let ghost candidates = ordered_reads::entries(range);
    match ordered_reads::last(&mut range) {
        Some((writer, entry)) => {
            proof {
                assert forall|other: u32|
                    writes@.contains_key(other) && other < reader implies other <= *writer by {
                    let i = choose|i: int|
                        0 <= i < candidates.len() && #[trigger] candidates[i].0 == other;
                    if i < candidates.len() - 1 {
                        assert(candidates[i].0 < candidates[candidates.len() - 1].0);
                    }
                }
            }
            if entry.estimate {
                Read::Dependency(*writer)
            } else {
                Read::Value {
                    origin: Origin::Published { writer: *writer, incarnation: entry.incarnation },
                    value: Some(&entry.value),
                }
            }
        },
        None => {
            let value = match initial {
                Some(value) => Some(value),
                None => None,
            };
            Read::Value { origin: Origin::Initial, value }
        },
    }
}

} // verus!
