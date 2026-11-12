//! What a proxy accepts and what it promises: requests, slot messages, the initial permits a
//! transaction carries, the events that arrive, and a transaction's committed result.
use super::super::versioned_dependency::link::Link;
use super::super::versioned_dependency::Message;
use crate::framework::permissions::{permit_for, Permit};
use crate::framework::spec::task::Task;
use crate::framework::store::{holds, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::PoolHandle;
use crate::verified_rt::task::committed;
use crate::verified_rt::vdc::declared_versions;
use crate::verified_rt::{Authorities, TaskCompletion, TaskSpec};
use vstd::imap::IMap;
use vstd::prelude::*;

verus! {

/// Coordinator-assigned invocation metadata. Initial permissions move only once.
pub struct Forwarded {
    pub task_id: TaskId,
    /// `hints[i]` names the proxy to ask for input `i`; missing entries use a local dependency.
    pub hints: Vec<Option<usize>>,
    pub initial: Tracked<IMap<ObjId, Permit>>,
}

/// Proxy `from` asks for a slot.
pub struct Request {
    pub obj: ObjId,
    pub version: SeqNum,
    pub from: usize,
}

/// The message has its slot's permit, under the object's authority, and the slot's value.
pub open spec fn carries<S: CommitStore>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    message: Message<S::Value>,
) -> bool {
    &&& auth_ids.contains_key(message.obj)
    &&& permit_for(message.permit@, (message.obj, message.version), auth_ids[message.obj])
    &&& store.value_at(auth_ids[message.obj], message.obj, message.version) == Some(message.value)
}

/// Each input's object has an authority, and `initial` has the permit of each input at the initial
/// version.
pub open spec fn has_initial_permits(
    inputs: Seq<ObjKey>,
    initial: IMap<ObjId, Permit>,
    auth_ids: IMap<ObjId, AuthorityId>,
) -> bool {
    forall|i: int|
        0 <= i < inputs.len() ==> {
            let (obj, version) = #[trigger] inputs[i];
            &&& auth_ids.contains_key(obj)
            &&& version.value == INITIAL_VERSION ==> initial.contains_key(obj) && permit_for(
                initial[obj],
                (obj, version),
                auth_ids[obj],
            )
        }
}

/// What a join of `handle` returns: the task's result on its inputs, with the `committed` fact that
/// the single-node worker proves.
pub open spec fn ends_committed<S: CommitStore, T: Task<S::Value>>(
    handle: PoolHandle<(T::Output, Tracked<TaskCompletion>)>,
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    inputs: Seq<ObjKey>,
    body: T,
) -> bool {
    forall|out: (T::Output, Tracked<TaskCompletion>)| #[trigger]
        handle.predicate(out) ==> {
            let versions = declared_versions(inputs);
            &&& out.0 == body.semantics(store.values_at(auth_ids, versions)).result
            &&& committed(store, auth_ids, versions, |state| body.semantics(state))
        }
}

/// What arrives at a proxy.
pub enum Event<V, T> {
    /// A forwarded transaction, with a hint per input and the initial permits it carries.
    Transaction {
        task_id: TaskId,
        spec: TaskSpec,
        hints: Vec<Option<usize>>,
        body: T,
        initial: Tracked<IMap<ObjId, Permit>>,
    },
    Request(Request),
    /// A slot message from another proxy.
    Reply(Message<V>),
}

/// The instance holds each object's initial version, each authority handle is its object's, and
/// the links carry requests for those objects and slot messages.
pub open spec fn setup_ok<S: CommitStore>(
    store: StoreHandle<S, ReadWrite>,
    requests: Seq<Link<Request>>,
    links: Seq<Link<Message<S::Value>>>,
    authorities: Authorities,
    auth_ids: IMap<ObjId, AuthorityId>,
) -> bool {
    &&& forall|obj: ObjId| #[trigger]
        auth_ids.contains_key(obj) ==> {
            &&& holds(store.id(), (obj, SeqNum { value: INITIAL_VERSION }), auth_ids[obj])
            &&& authorities.handles.contains_key(obj)
            &&& authorities.handles[obj].constant() == (obj, auth_ids[obj])
        }
    &&& forall|i: int, request: Request|
        0 <= i < requests.len() ==> (#[trigger] requests[i].predicate(request)
            <==> auth_ids.contains_key(request.obj))
    &&& forall|i: int, message: Message<S::Value>|
        0 <= i < links.len() ==> (#[trigger] links[i].predicate(message) <==> carries(
            store,
            auth_ids,
            message,
        ))
}

} // verus!
