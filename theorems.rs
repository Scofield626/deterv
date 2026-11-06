//! The top-level theorems: both runtimes implement `framework/spec/runtime.rs`.
//!
//! As in VNR's `lib.rs`, each theorem is empty; it holds only if the named type implements
//! `DeterministicRuntime` for all its parameters, and Verus checks that impl's `finish` against it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::framework::spec::runtime::deterministic;
use crate::framework::spec::task::Task;
use crate::framework::store::{CommitStore, Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::{ObjId, SeqNum};
use crate::verified_rt::TaskHandle;
use vstd::prelude::*;

verus! {

/// The pessimistic runtime finishes its registration log as sequential execution in log order.
pub proof fn pessimistic_runtime_is_deterministic<S: CommitStore, R>()
    ensures
        deterministic::<
            S::Value,
            (Vec<TaskHandle<S, R>>, Vec<(ObjId, SeqNum)>),
            crate::verified_rt::Runtime<S>,
        >(),
{
}

/// The optimistic runtime finishes each epoch as sequential execution in input order.
pub proof fn optimistic_runtime_is_deterministic<
    'a,
    S: OptimisticCommitStore + 'static,
    T: Task<S::Value> + Send + 'static,
>() where S::Value: 'static, T::Output: Send + 'static
    ensures
        deterministic::<
            S::Value,
            (StoreHandle<S, Optimistic>, Vec<T>),
            crate::verified_optimistic_rt::Runtime<'a, S>,
        >(),
{
}

} // verus!
