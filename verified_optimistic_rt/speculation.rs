//! Speculative execution for one transaction.
//! Each invocation records reads and buffers writes; a retry creates a fresh speculative output.
//! The coordinator validates the reads before committing the writes and returning the result.
//! Execution evidence binds a callback's complete output and read sequence to the storage it read.
// Postconditions name a `&mut` argument's entry value with `old` and its exit value with `final`.
#![verifier::deprecated_postcondition_mut_ref_style(false)]

use super::validation::reads_match;
use crate::framework::spec::task::{reads_determine_output, TaskSemantics};
use crate::framework::spec::versions::head_version;
use crate::framework::store::{write_data_objs, StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::{ObjId, SeqNum, INITIAL_VERSION};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// During an epoch, `store` holds no versions.
/// Each object that `epoch_local_committed` advanced has a value and a later version.
pub(super) open spec fn layered<S: VersionedCommitStore>(
    store: StoreHandle<S, Versioned>,
    epoch_local_committed: StoreHandle<S, Versioned>,
) -> bool {
    &&& store.versions() == IMap::<ObjId, SeqNum>::empty()
    &&& epoch_local_committed.versions().dom().subset_of(epoch_local_committed.values().dom())
    &&& forall|o: ObjId| #[trigger]
        epoch_local_committed.versions().contains_key(o)
            ==> epoch_local_committed.versions()[o].value != INITIAL_VERSION
}

/// Values a view reads; a retry also sees objects this epoch advanced in `epoch_local_committed`.
pub(super) open spec fn view_values<S: VersionedCommitStore>(
    store: StoreHandle<S, Versioned>,
    epoch_local_committed: Option<&StoreHandle<S, Versioned>>,
) -> IMap<ObjId, S::Value> {
    match epoch_local_committed {
        Some(epoch_local_committed) => store.layered_values(*epoch_local_committed),
        None => store.values(),
    }
}

/// Versions a view records.
pub(super) open spec fn view_versions<S: VersionedCommitStore>(
    store: StoreHandle<S, Versioned>,
    epoch_local_committed: Option<&StoreHandle<S, Versioned>>,
) -> IMap<ObjId, SeqNum> {
    match epoch_local_committed {
        Some(epoch_local_committed) => epoch_local_committed.versions(),
        None => store.versions(),
    }
}

/// Read access for one callback invocation, with a fresh read sequence.
/// Each read records its object and version, including repeated reads and absent objects.
/// `get` is the only way to read storage through the view, and it always records the read.
#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: VersionedCommitStore> {
    store: &'a StoreHandle<S, Versioned>,
    // A retry reads the objects this epoch advanced from the epoch-local committed store.
    epoch_local_committed: Option<&'a StoreHandle<S, Versioned>>,
    reads: Vec<(ObjId, SeqNum)>,
}

impl<'a, S: VersionedCommitStore> ReadView<'a, S> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& reads_match(self.reads@, view_versions(*self.store, self.epoch_local_committed))
        &&& self.epoch_local_committed matches Some(epoch_local_committed) ==> layered(
            *self.store,
            *epoch_local_committed,
        )
    }

    pub closed spec fn values(&self) -> IMap<ObjId, S::Value> {
        view_values(*self.store, self.epoch_local_committed)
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
            // Exactly one read is appended, and it names `object`.
            final(self).reads().drop_last() == old(self).reads(),
            final(self).reads().last().0 == object,
            final(self).reads().len() == old(self).reads().len() + 1,
    {
        let (value, version) = self.read_layered(&object);
        self.record((object, version));
        proof {
            assert(self.reads@.drop_last() =~= old(self).reads@);
        }
        value
    }

    /// Read the epoch-local committed store if this epoch advanced the object, otherwise the store.
    fn read_layered(&self, object: &ObjId) -> (out: (Option<S::Value>, SeqNum))
        ensures
            out.0 == self.values().get(*object),
            out.1 == head_version(view_versions(*self.store, self.epoch_local_committed), *object),
    {
        proof {
            use_type_invariant(self);
        }
        match self.epoch_local_committed {
            Some(epoch_local_committed) => {
                let (value, version) = epoch_local_committed.read(object);
                if version.value != INITIAL_VERSION {
                    (value, version)
                } else {
                    self.store.read(object)
                }
            },
            None => self.store.read(object),
        }
    }

    /// Append one read whose version matches the view's versions, keeping the type invariant.
    fn record(&mut self, read: (ObjId, SeqNum))
        requires
            read.1 == head_version(view_versions(*self.store, self.epoch_local_committed), read.0),
        ensures
            final(self).store == old(self).store,
            final(self).epoch_local_committed == old(self).epoch_local_committed,
            final(self).reads() == old(self).reads().push(read),
    {
        proof {
            use_type_invariant(&*self);
        }
        // Verus rejects `self.reads.push(read)`: `push` may unwind while it borrows a field
        // of a type with an invariant. `swap` cannot unwind, so move the Vec out and back.
        let mut reads = Vec::new();
        std::mem::swap(&mut reads, &mut self.reads);
        reads.push(read);
        self.reads = reads;
    }
}

/// The handle whose versions a view records: `epoch_local_committed` on retry, else `store`.
fn recorded<'a, S: VersionedCommitStore>(
    store: &'a StoreHandle<S, Versioned>,
    epoch_local_committed: Option<&'a StoreHandle<S, Versioned>>,
) -> (handle: &'a StoreHandle<S, Versioned>)
    ensures
        handle.versions() == view_versions(*store, epoch_local_committed),
{
    match epoch_local_committed {
        Some(epoch_local_committed) => epoch_local_committed,
        None => store,
    }
}

/// Callback contract: from a fresh view, the callback returns `semantics` of the view's values.
/// Its read set must cover every object that output depends on, including branch-dependent reads.
/// Verus checks it for verified callbacks; otherwise it is the deterministic-task assumption.
#[verifier::prophetic]
pub open spec fn deterministic_optimistic_task<S: VersionedCommitStore, F, R>(
    task: F,
    semantics: TaskSemantics<S::Value, R>,
) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) {
    forall|view: &mut ReadView<S>, out: (R, Vec<(ObjId, S::Value)>)| #[trigger]
        task.ensures((view,), out) && view.reads().len() == 0 ==> {
            &&& semantics(view.values()).result == out.0
            &&& semantics(view.values()).writes == out.1@
            &&& reads_determine_output(
                semantics,
                view.values(),
                write_data_objs(final(view).reads()),
            )
        }
}

/// Check that a callback left its `&mut ReadView` on the original store.
/// Trusted premise: two live borrows of one non-zero-sized address denote one handle.
/// Callbacks cannot construct a `ReadView`, so this check cannot fail.
#[verifier::external_body]
fn assert_same_store<S: VersionedCommitStore>(
    a: &StoreHandle<S, Versioned>,
    b: &StoreHandle<S, Versioned>,
)
    ensures
        a.versions() == b.versions(),
{
    // Distinct zero-sized values can share an address, so reject them.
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
    // `view` is the view at entry; `final(view)` is the view when the callback's borrow ends.
    // `final` refers to a future value, so this spec and its callers are prophetic.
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

    /// The recorded attempt's output and read set match `semantics` at its input values.
    pub(super) proof fn lemma_matches_semantics<S: VersionedCommitStore<Value = V>>(
        self,
        semantics: TaskSemantics<V, R>,
    ) where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>)
        requires
            self.invoked::<S>(),
            deterministic_optimistic_task::<S, F, R>(self.task(), semantics),
        ensures
            semantics(self.input_state()).result == self.result(),
            semantics(self.input_state()).writes == self.writes(),
            reads_determine_output(semantics, self.input_state(), write_data_objs(self.reads())),
    {
        let (view, output) = choose|view: &mut ReadView<S>, output: (R, Vec<(ObjId, V)>)|
            {
                &&& #[trigger] self.task.ensures((view,), output)
                &&& view.values() == self.input_state
                &&& view.reads() == Seq::<(ObjId, SeqNum)>::empty()
                &&& final(view).reads() == self.reads
                &&& output.0 == self.result
                &&& output.1@ == self.writes
            };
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

    /// One invocation of `task` that read `values` and recorded `versions`.
    #[verifier::prophetic]
    pub(super) open spec fn from<S: VersionedCommitStore<Value = V>>(
        self,
        task: F,
        task_id: nat,
        values: IMap<ObjId, V>,
        versions: IMap<ObjId, SeqNum>,
    ) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        &&& self.wf()
        &&& self.execution@.invoked::<S>()
        &&& self.execution@.task() == task
        &&& self.execution@.task_id() == task_id
        &&& self.execution@.input_state() == values
        &&& reads_match(self.reads@, versions)
    }
}

/// A pool job speculates against the shared epoch-start store.
pub(super) async fn speculate_shared<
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
        out.1.from::<S>(task, task_id@, (*store).values(), (*store).versions()),
{
    speculate(&store, None, task, task_id)
}

/// Speculate with a fresh read sequence, including on retry.
/// Return the task for possible retry.
pub(super) fn speculate<
    S: VersionedCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(
    store: &StoreHandle<S, Versioned>,
    epoch_local_committed: Option<&StoreHandle<S, Versioned>>,
    task: F,
    task_id: Ghost<nat>,
) -> (out: (F, Speculation<F, S::Value, R>))
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
        epoch_local_committed matches Some(epoch_local_committed) ==> layered(
            *store,
            *epoch_local_committed,
        ),
    ensures
        out.0 == task,
        out.1.from::<S>(
            task,
            task_id@,
            view_values(*store, epoch_local_committed),
            view_versions(*store, epoch_local_committed),
        ),
{
    // Run the callback on a fresh view; `fresh` keeps the entry state for the proof below.
    let mut view = ReadView::<S> { store, epoch_local_committed, reads: Vec::new() };
    let ghost fresh = view;
    let output = task(&mut view);

    // The type invariant matches the reads to the versions of `view`'s recorded handle.
    // The trusted check shows that those equal the versions of `epoch_local_committed`,
    // or of `store` without one.
    proof {
        use_type_invariant(&view);
    }
    assert_same_store(
        recorded(view.store, view.epoch_local_committed),
        recorded(store, epoch_local_committed),
    );

    // Package the reads and output as execution evidence.
    let reads = view.reads;
    let (result, writes) = output;
    let tracked execution = Execution {
        task,
        task_id: task_id@,
        input_state: view_values(*store, epoch_local_committed),
        reads: reads@,
        writes: writes@,
        result,
    };

    // Witness `invoked` with the call's `&mut` argument: it started as `fresh` and ended as `view`.
    proof {
        let v = choose|v: &mut ReadView<S>| #[trigger]
            task.ensures((v,), output) && *v == fresh && *final(v) == view;
        assert(execution.task.ensures((v,), output));
    }
    (task, Speculation { reads, writes, result, execution: Tracked(execution) })
}

} // verus!
