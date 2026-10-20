//! Speculative execution for one transaction.
//! Each invocation records reads and buffers writes; a retry creates a fresh speculative output.
//! The coordinator validates the reads before committing the writes and returning the result.
//! Execution evidence binds a callback's complete output to the storage it read.
use super::validation::reads_match;
use crate::framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::{ObjId, SeqNum, INITIAL_VERSION};
use std::sync::Arc;
use vstd::cell::invcell::InvCell;
use vstd::predicate::Predicate;
use vstd::prelude::*;

verus! {

/// Every recorded read observed its version in `versions`.
struct ReadsMatch {
    versions: IMap<ObjId, SeqNum>,
}

impl Predicate<Vec<(ObjId, SeqNum)>> for ReadsMatch {
    closed spec fn predicate(&self, reads: Vec<(ObjId, SeqNum)>) -> bool {
        reads_match(reads@, self.versions)
    }
}

/// During an epoch, `store` holds no versions; each object `overlay` advanced has a value and a later version.
pub(super) open spec fn layered<S: VersionedCommitStore>(
    store: StoreHandle<S, Versioned>,
    overlay: StoreHandle<S, Versioned>,
) -> bool {
    &&& store.versions() == IMap::<ObjId, SeqNum>::empty()
    &&& overlay.versions().dom().subset_of(overlay.values().dom())
    &&& forall|o: ObjId| #[trigger]
        overlay.versions().contains_key(o) ==> overlay.versions()[o].value != INITIAL_VERSION
}

/// Values a view reads; a retry also sees the objects this epoch advanced in `overlay`.
pub(super) open spec fn view_values<S: VersionedCommitStore>(
    store: StoreHandle<S, Versioned>,
    overlay: Option<&StoreHandle<S, Versioned>>,
) -> IMap<ObjId, S::Value> {
    match overlay {
        Some(overlay) => store.layered_values(*overlay),
        None => store.values(),
    }
}

/// Versions a view records.
pub(super) open spec fn view_versions<S: VersionedCommitStore>(
    store: StoreHandle<S, Versioned>,
    overlay: Option<&StoreHandle<S, Versioned>>,
) -> IMap<ObjId, SeqNum> {
    match overlay {
        Some(overlay) => overlay.versions(),
        None => store.versions(),
    }
}

/// Read access for one callback invocation, with a fresh read sequence.
/// Each read records its object and version, including repeated reads and absent objects.
/// The callback only borrows the view, so its reads stay tied to this storage.
#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: VersionedCommitStore> {
    store: &'a StoreHandle<S, Versioned>,
    // A retry reads the objects this epoch advanced from the overlay.
    overlay: Option<&'a StoreHandle<S, Versioned>>,
    reads: InvCell<Vec<(ObjId, SeqNum)>, ReadsMatch>,
}

impl<'a, S: VersionedCommitStore> ReadView<'a, S> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.reads.predicate() == (ReadsMatch {
            versions: view_versions(*self.store, self.overlay),
        })
        &&& self.overlay matches Some(overlay) ==> layered(*self.store, *overlay)
    }

    pub closed spec fn values(&self) -> IMap<ObjId, S::Value> {
        view_values(*self.store, self.overlay)
    }

    /// Return the current value and record its version, even when the object is absent.
    pub fn get(&self, object: ObjId) -> (value: Option<S::Value>)
        ensures
            value == self.values().get(object),
    {
        proof {
            use_type_invariant(self);
        }
        let (value, version) = match self.overlay {
            Some(overlay) => {
                let (value, version) = overlay.read(&object);
                if version.value != INITIAL_VERSION {
                    (value, version)
                } else {
                    self.store.read(&object)
                }
            },
            None => self.store.read(&object),
        };
        let mut reads = self.reads.replace(Vec::new());
        reads.push((object, version));
        self.reads.set(reads);
        value
    }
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
    // The callback returned this result and these writes from a view of `input_state`.
    pub(super) closed spec fn invoked<S: VersionedCommitStore<Value = V>>(self) -> bool where
        F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, V)>),
     {
        exists|view: &ReadView<S>, output: (R, Vec<(ObjId, V)>)|
            {
                &&& #[trigger] self.task.ensures((view,), output)
                &&& view.values() == self.input_state
                &&& output.0 == self.result
                &&& output.1@ == self.writes
            }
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
    pub(super) open spec fn from<S: VersionedCommitStore<Value = V>>(
        self,
        task: F,
        task_id: nat,
        values: IMap<ObjId, V>,
        versions: IMap<ObjId, SeqNum>,
    ) -> bool where F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, V)>) {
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
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(store: Arc<StoreHandle<S, Versioned>>, task: F, task_id: Ghost<nat>) -> (out: (
    F,
    Speculation<F, S::Value, R>,
))
    requires
        forall|view: &ReadView<S>| #[trigger] task.requires((view,)),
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
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(
    store: &StoreHandle<S, Versioned>,
    overlay: Option<&StoreHandle<S, Versioned>>,
    task: F,
    task_id: Ghost<nat>,
) -> (out: (F, Speculation<F, S::Value, R>))
    requires
        forall|view: &ReadView<S>| #[trigger] task.requires((view,)),
        overlay matches Some(overlay) ==> layered(*store, *overlay),
    ensures
        out.0 == task,
        out.1.from::<S>(
            task,
            task_id@,
            view_values(*store, overlay),
            view_versions(*store, overlay),
        ),
{
    let ghost observed = ReadsMatch { versions: view_versions(*store, overlay) };
    let view = ReadView::<S> { store, overlay, reads: InvCell::new(Vec::new(), Ghost(observed)) };
    let output = task(&view);
    let reads = view.reads.into_inner();
    let ghost returned = output;
    let (result, writes) = output;
    let tracked execution = Execution {
        task,
        task_id: task_id@,
        input_state: view_values(*store, overlay),
        reads: reads@,
        writes: writes@,
        result,
    };
    assert(execution.task.ensures((&view,), returned));
    (task, Speculation { reads, writes, result, execution: Tracked(execution) })
}

} // verus!
