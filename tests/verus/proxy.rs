//! Callers of a proxy: each call below meets its handler's contract, and each `reject_*`
//! configuration breaks one clause of it.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../distributed/proxy/mod.rs"]
pub mod proxy;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;
#[path = "../../distributed/versioned_dependency/mod.rs"]
pub mod versioned_dependency;

use framework::permissions::Permit;
use framework::spec::task::Task;
use framework::store::{holds_initial, CommitStore, ReadWrite, StoreHandle};
use framework::types::*;
use proxy::{carries, has_initial_permits, setup_ok, Proxy, Request};
use std::sync::Arc;
use verified_rt::{Authorities, TaskSpec, TrustedPool};
use versioned_dependency::link::Link;
use versioned_dependency::Message;
use vstd::prelude::*;

verus! {

pub fn callers<S: CommitStore + 'static, T: Task<S::Value> + Send + 'static>(
    proxy: &mut Proxy<S>,
    pool: &TrustedPool,
    spec: TaskSpec,
    hints: Vec<Option<usize>>,
    body: T,
    initial: Tracked<IMap<ObjId, Permit>>,
    message: Message<S::Value>,
    request: Request,
    other: (ObjId, S::Value),
) where T::Output: Send + 'static
    requires
        old(proxy).wf(),
        has_initial_permits(spec.view(), initial@, old(proxy).auth_ids()),
        spec.view().len() > 0 && spec.view()[0].1.value == INITIAL_VERSION,
        carries(old(proxy).store_view(), old(proxy).auth_ids(), message),
        old(proxy).auth_ids().contains_key(request.obj),
{
    // A transaction at an initial version carries that version's permit; its hints are arbitrary.
    #[cfg(reject_missing_initial_permit)]
    let initial = Tracked(IMap::tracked_empty());
    let _ = proxy.run(pool, 0, spec, hints, body, initial);

    // Any proxy may ask for any slot of an object that has an authority.
    #[cfg(reject_unknown_object)]
    let request = Request { obj: other.0, ..request };
    proxy.request(pool, request);

    // A reply has its slot's value.
    #[cfg(reject_other_value)]
    let message = Message { value: other.1, ..message };
    proxy.reply(message);
}

/// Another proxy's instance starts with the same contents as the first one's.
pub fn another_proxy<S: CommitStore>(
    a: &StoreHandle<S, ReadWrite>,
    other: S,
    requests: Arc<Vec<Link<Request>>>,
    links: Arc<Vec<Link<Message<S::Value>>>>,
    authorities: Arc<Tracked<Authorities>>,
    auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
) -> (proxy: Proxy<S>)
    requires
        holds_initial(a.id()),
        links.len() > 0,
        setup_ok(*a, requests@, links@, authorities@, auth_ids@),
    ensures
        proxy.wf(),
{
    // An instance that holds nothing cannot give a transaction its initial versions.
    #[cfg(reject_instance_without_genesis)]
    let b = a.instance(other);
    #[cfg(not(reject_instance_without_genesis))]
    let b = a.genesis(other, auth_ids);
    Proxy::new(0, Arc::new(b), requests, links, authorities, auth_ids)
}

} // verus!
