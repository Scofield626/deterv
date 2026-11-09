//! Lemmas about the registration log.
use crate::framework::spec::sequential::*;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// An input version identifies either genesis or the last earlier access.
/// The last accessor's output count equals this prefix's input count.
pub proof fn lemma_last_accessor(log: Seq<Transaction>, obj: ObjId)
    ensures
        match last_accessor(log, obj) {
            None => access_count(log, obj) == 0 && forall|i: int|
                0 <= i < log.len() ==> !#[trigger] log[i].access_set.contains(obj),
            Some(p) => 0 <= p < log.len() && log[p].access_set.contains(obj) && access_count(
                log,
                obj,
            ) == access_count(log.take(p), obj) + 1 && forall|i: int|
                p < i < log.len() ==> !#[trigger] log[i].access_set.contains(obj),
        },
    decreases log.len(),
{
    broadcast use vstd::seq::group_seq_axioms;

    if log.len() > 0 {
        let prefix = log.drop_last();
        if log.last().access_set.contains(obj) {
            assert(prefix == log.take(log.len() as int - 1));
        } else {
            lemma_last_accessor(prefix, obj);
            match last_accessor(prefix, obj) {
                None => {
                    assert forall|i: int|
                        0 <= i < log.len() implies !#[trigger] log[i].access_set.contains(obj) by {
                        if i < prefix.len() {
                            assert(prefix[i] == log[i]);
                        }
                    }
                },
                Some(p) => {
                    assert(prefix.take(p) =~= log.take(p));
                    assert forall|i: int|
                        p < i < log.len() implies !#[trigger] log[i].access_set.contains(obj) by {
                        if i < prefix.len() {
                            assert(prefix[i] == log[i]);
                        }
                    }
                },
            }
        }
    }
}

/// A log prefix has no more accesses than the log.
pub proof fn lemma_access_count_take(log: Seq<Transaction>, k: int, obj: ObjId)
    requires
        0 <= k <= log.len(),
    ensures
        access_count(log.take(k), obj) <= access_count(log, obj),
    decreases log.len() - k,
{
    if k < log.len() {
        lemma_access_count_take(log, k + 1, obj);
        assert(log.take(k + 1).drop_last() =~= log.take(k));
    }
    assert(log.take(log.len() as int) =~= log);
}

} // verus!
