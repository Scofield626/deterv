#![verifier::deprecated_postcondition_mut_ref_style(false)]
//! Speculative execution for one transaction.
//! Each invocation records reads and buffers writes; a retry creates a fresh speculative output.
//! The coordinator validates the reads before committing the writes and returning the result.
//! Execution evidence binds a callback's complete output and read sequence to the storage it read.
use super::validation::reads_match;
use crate::framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::{ObjId, SeqNum};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Read access for one callback invocation, with a fresh read sequence.
/// Each read records its object and version, including repeated reads and absent objects.
/// `get` is the only way to read storage through the view, and it always records the read.
#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: VersionedCommitStore> {
    store: &'a StoreHandle<S, Versioned>,
    reads: Vec<(ObjId, SeqNum)>,
}

impl<'a, S: VersionedCommitStore> ReadView<'a, S> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        reads_match(self.reads@, self.store.versions())
    }

    pub closed spec fn values(&self) -> IMap<ObjId, S::Value> {
        self.store.values()
    }

    /// Objects read so far, in order, with the versions they had.
    pub closed spec fn reads(&self) -> Seq<(ObjId, SeqNum)> {
        self.reads@
    }

    /// Return the current value and record its version, even when the object is absent.
    pub fn get(&mut self, object: ObjId) -> (value: Option<S::Value>)
        ensures
            value == old(self).values().get(object),
            final(self).values() == old(self).values(),
            final(self).reads().drop_last() == old(self).reads(),
            final(self).reads().last().0 == object,
            final(self).reads().len() == old(self).reads().len() + 1,
    {
        proof {
            use_type_invariant(&*self);
        }
        let (value, version) = self.store.read(&object);
        // Pushing through a field borrow could unwind with the invariant broken.
        let mut reads = Vec::new();
        std::mem::swap(&mut reads, &mut self.reads);
        reads.push((object, version));
        self.reads = reads;
        proof {
            assert(self.reads@.drop_last() =~= old(self).reads@);
        }
        value
    }
}

/// Some invocation of `task` from a fresh view of `values` returns `output`.
#[verifier::prophetic]
pub open spec fn fresh_invocation<S: VersionedCommitStore, F, R>(
    task: F,
    values: IMap<ObjId, S::Value>,
    output: (R, Seq<(ObjId, S::Value)>),
) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) {
    exists|view: &mut ReadView<S>, out: (R, Vec<(ObjId, S::Value)>)|
        {
            &&& #[trigger] task.ensures((view,), out)
            &&& view.values() == values
            &&& view.reads() == Seq::<(ObjId, SeqNum)>::empty()
            &&& out.0 == output.0
            &&& out.1@ == output.1
        }
}

/// `values` agrees with the view's input on every object the callback read through it.
#[verifier::prophetic]
pub open spec fn agrees_on_reads<S: VersionedCommitStore>(
    view: &mut ReadView<S>,
    values: IMap<ObjId, S::Value>,
) -> bool {
    forall|k: int|
        0 <= k < final(view).reads().len() ==> values.get(#[trigger] final(view).reads()[k].0)
            == view.values().get(final(view).reads()[k].0)
}

/// Application assumption: a callback's output depends only on the values of objects it reads.
/// A second invocation returns the same output when its view agrees on every object the first read.
#[verifier::prophetic]
pub open spec fn read_deterministic<S: VersionedCommitStore, F, R>(task: F) -> bool where
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
 {
    forall|
        v1: &mut ReadView<S>,
        o1: (R, Vec<(ObjId, S::Value)>),
        v2: &mut ReadView<S>,
        o2: (R, Vec<(ObjId, S::Value)>),
    |
        #![trigger task.ensures((v1,), o1), task.ensures((v2,), o2)]
        {
            &&& task.ensures((v1,), o1)
            &&& task.ensures((v2,), o2)
            &&& v1.reads().len() == 0
            &&& v2.reads().len() == 0
            &&& agrees_on_reads(v1, v2.values())
        } ==> o1.0 == o2.0 && o1.1@ == o2.1@
}

/// Trusted address check: a sized handle has one address while borrowed.
/// Callbacks cannot construct a `ReadView`, so this check cannot fail.
#[verifier::external_body]
fn assert_same_store<S: VersionedCommitStore>(
    a: &StoreHandle<S, Versioned>,
    b: &StoreHandle<S, Versioned>,
)
    ensures
        a.versions() == b.versions(),
{
    assert!(std::mem::size_of_val(a) != 0 && std::ptr::eq(a, b), "callback replaced its read view");
}

/// A retry can change reads, writes, and result without changing the transaction identity.
/// Only `speculate` constructs this evidence, binding all three to one verified callback invocation.
/// Private fields prevent the coordinator from relabeling or mixing initial and retry outputs.
pub(super) tracked struct Execution<F, V, R> {
    ghost task: F,
    ghost task_id: nat,
    // Shared store state visible to this callback, including objects it did not read.
    // This proof-only map binds the callback's input view to its output; it is not copied at runtime.
    ghost input_state: IMap<ObjId, V>,
    // Recorded (object, version) pairs; each read value is input_state.get(object).
    ghost reads: Seq<(ObjId, SeqNum)>,
    // Buffered (object, value) pairs returned by the callback.
    ghost writes: Seq<(ObjId, V)>,
    ghost result: R,
}

impl<F, V, R> Execution<F, V, R> {
    // Some call from a fresh view of `input_state` made these reads and returned this output.
    // Only `speculate` constructs the evidence, so the call is the one that ran.
    #[verifier::prophetic]
    pub(super) closed spec fn invoked<S: VersionedCommitStore<Value = V>>(self) -> bool where
        F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>),
     {
        exists|view: &mut ReadView<S>, output: (R, Vec<(ObjId, V)>)|
            {
                &&& #[trigger] self.task.ensures((view,), output)
                &&& view.values() == self.input_state
                &&& view.reads() == Seq::<(ObjId, SeqNum)>::empty()
                &&& final(view).reads() == self.reads
                &&& output.0 == self.result
                &&& output.1@ == self.writes
            }
    }

    /// A read-deterministic callback returns this output from any fresh view agreeing on its reads.
    pub(super) proof fn lemma_deterministic<S: VersionedCommitStore<Value = V>>(
        self,
        values: IMap<ObjId, V>,
        output: (R, Seq<(ObjId, V)>),
    ) where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>)
        requires
            self.invoked::<S>(),
            read_deterministic::<S, F, R>(self.task()),
            fresh_invocation::<S, F, R>(self.task(), values, output),
            forall|k: int|
                0 <= k < self.reads().len() ==> values.get(#[trigger] self.reads()[k].0)
                    == self.input_state().get(self.reads()[k].0),
        ensures
            output == (self.result(), self.writes()),
    {
        let (v1, o1) = choose|v: &mut ReadView<S>, o: (R, Vec<(ObjId, V)>)| {
            &&& #[trigger] self.task.ensures((v,), o)
            &&& v.values() == self.input_state
            &&& v.reads() == Seq::<(ObjId, SeqNum)>::empty()
            &&& final(v).reads() == self.reads
            &&& o.0 == self.result
            &&& o.1@ == self.writes
        };
        let (v2, o2) = choose|v: &mut ReadView<S>, o: (R, Vec<(ObjId, V)>)| {
            &&& #[trigger] self.task.ensures((v,), o)
            &&& v.values() == values
            &&& v.reads() == Seq::<(ObjId, SeqNum)>::empty()
            &&& o.0 == output.0
            &&& o.1@ == output.1
        };
        assert(agrees_on_reads(v1, v2.values())) by {
            assert forall|k: int| 0 <= k < self.reads().len() implies #[trigger] final(v1).reads()[k]
                == self.reads()[k] by {}
        }
        assert(self.task.ensures((v1,), o1) && self.task.ensures((v2,), o2));
    }

    // Open contracts expose these identity facts without exposing private fields.
    pub(super) closed spec fn task(self) -> F {
        self.task
    }

    pub(super) closed spec fn task_id(self) -> nat {
        self.task_id
    }

    // The coordinator uses these values to prove its public completion contract.
    pub(super) closed spec fn input_state(self) -> IMap<ObjId, V> {
        self.input_state
    }

    pub(super) closed spec fn reads(self) -> Seq<(ObjId, SeqNum)> {
        self.reads
    }

    pub(super) closed spec fn writes(self) -> Seq<(ObjId, V)> {
        self.writes
    }

    pub(super) closed spec fn result(self) -> R {
        self.result
    }
}

/// Output of one callback invocation; writes remain buffered until commit.
/// A retry replaces this entire value, including its reads, writes, and result.
pub(super) struct Speculation<F, V, R> {
    pub(super) reads: Vec<(ObjId, SeqNum)>,
    pub(super) writes: Vec<(ObjId, V)>,
    pub(super) result: R,
    pub(super) execution: Tracked<Execution<F, V, R>>,
}

impl<F, V, R> Speculation<F, V, R> {
    pub(super) open spec fn wf(self) -> bool {
        &&& self.reads@ == self.execution@.reads()
        &&& self.writes@ == self.execution@.writes()
        &&& self.result == self.execution@.result()
    }

    /// One invocation of `task` that read `store`.
    #[verifier::prophetic]
    pub(super) open spec fn from<S: VersionedCommitStore<Value = V>>(
        self,
        task: F,
        task_id: nat,
        store: StoreHandle<S, Versioned>,
    ) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        &&& self.wf()
        &&& self.execution@.invoked::<S>()
        &&& self.execution@.task() == task
        &&& self.execution@.task_id() == task_id
        &&& self.execution@.input_state() == store.values()
        &&& reads_match(self.reads@, store.versions())
    }
}

/// Speculate with a fresh read sequence, including on retry.
/// Return the task for possible retry.
pub(super) async fn speculate<
    S: VersionedCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(store: Arc<StoreHandle<S, Versioned>>, task: F, task_id: Ghost<nat>) -> (out: (
    F,
    Speculation<F, S::Value, R>,
))
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        out.0 == task,
        out.1.from::<S>(task, task_id@, *store),
{
    let mut view = ReadView::<S> { store: &store, reads: Vec::new() };
    let ghost fresh = view;
    let output = task(&mut view);
    proof {
        use_type_invariant(&view);
    }
    assert_same_store(view.store, &store);
    let reads = view.reads;
    let (result, writes) = output;
    let tracked execution = Execution {
        task,
        task_id: task_id@,
        input_state: store.values(),
        reads: reads@,
        writes: writes@,
        result,
    };
    proof {
        let v = choose|v: &mut ReadView<S>| #[trigger] task.ensures((v,), output) && *v == fresh
            && *final(v) == view;
        assert(execution.task.ensures((v,), output));
    }
    (task, Speculation { reads, writes, result, execution: Tracked(execution) })
}

} // verus!
