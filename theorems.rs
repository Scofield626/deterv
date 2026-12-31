//! The top-level theorems: both runtimes are deterministic.
//!
//! Each theorem is empty: it holds only if the named runtime implements `DeterministicRuntime`
//! for all its parameters, and Verus checks that implementation's `finish` and `lemma_live`
//! against the trait.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::framework::spec::runtime::deterministic;
use crate::framework::spec::task::Task;
use crate::framework::store::{CommitStore, OptimisticCommitStore};
use vstd::prelude::*;

verus! {

/// The pessimistic runtime finishes its tasks as sequential execution in log order.
pub proof fn pessimistic_runtime_is_deterministic<S: CommitStore, T: Task<S::Value>>()
    ensures
        deterministic::<S, T, crate::verified_rt::Runtime<S, T>>(),
{
}

/// The optimistic runtime finishes each epoch as sequential execution in submission order.
pub proof fn optimistic_runtime_is_deterministic<
    'a,
    S: OptimisticCommitStore + 'static,
    T: Task<S::Value> + Send + 'static,
>() where S::Value: 'static, T::Output: Send + 'static
    ensures
        deterministic::<S, T, crate::verified_optimistic_rt::Runtime<'a, S, T>>(),
{
}

} // verus!
