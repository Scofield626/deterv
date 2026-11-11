//! A proxy: one store instance that runs forwarded transactions with the pessimistic worker.
//!
//! Each (object, version) slot of the instance has one cell in the proxy's slot table. A
//! transaction takes each input from its cell, or from an initial permit it carries, and releases
//! its outputs into their cells; for an input with a hint it sends a request. A request relays a
//! cell's permit to another proxy over a link, and a reply relays a received permit into a cell.
//!
//! - `spec.rs`: what a proxy accepts and what it promises
//! - `slots.rs`: the slot table
#![deny(unsafe_code)]
mod slots;
mod spec;

use super::versioned_dependency::link::Link;
use super::versioned_dependency::{Message, RemoteSlot};
use crate::framework::permissions::{ObjInvariant, Permit};
use crate::framework::spec::task::Task;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::framework::versioned_dependency::relay;
use crate::verified_rt::authority_cell::{AuthorityCell, PriorCell};
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
use crate::verified_rt::task::{collect_authority_handles, committed, run_registered_task};
use crate::verified_rt::vdc::{declared_versions, task_spec_well_formed, TaskCells};
use crate::verified_rt::{Authorities, TaskCompletion, TaskSpec};
use slots::{cell_of, SlotTable};
pub use spec::{carries, ends_committed, has_initial_permits, setup_ok, Event, Request};
use std::sync::Arc;
use vstd::imap::IMap;
use vstd::prelude::*;

verus! {

/// One store instance, its slot table, and the links to every proxy.
#[verifier::reject_recursive_types(S)]
pub struct Proxy<S: CommitStore> {
    id: usize,
    store: Arc<StoreHandle<S, ReadWrite>>,
    slots: SlotTable,
    /// `requests[i]` carries requests to proxy `i`, and `links[i]` slot messages.
    requests: Arc<Vec<Link<Request>>>,
    links: Arc<Vec<Link<Message<S::Value>>>>,
    authorities: Arc<Tracked<Authorities>>,
    auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
}

impl<S: CommitStore> Proxy<S> {
    pub closed spec fn store_view(&self) -> StoreHandle<S, ReadWrite> {
        *self.store
    }

    /// Each object's authority.
    pub closed spec fn auth_ids(&self) -> IMap<ObjId, AuthorityId> {
        self.auth_ids@
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.id < self.links.len()
        &&& setup_ok(*self.store, self.requests@, self.links@, self.authorities@, self.auth_ids@)
        &&& self.slots.wf(self.auth_ids@, self.store.id())
    }

    pub fn new(
        id: usize,
        store: Arc<StoreHandle<S, ReadWrite>>,
        requests: Arc<Vec<Link<Request>>>,
        links: Arc<Vec<Link<Message<S::Value>>>>,
        authorities: Arc<Tracked<Authorities>>,
        auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
    ) -> (proxy: Self)
        requires
            id < links.len(),
            setup_ok(*store, requests@, links@, authorities@, auth_ids@),
        ensures
            proxy.wf(),
            proxy.store_view() == *store,
            proxy.auth_ids() == auth_ids@,
    {
        Proxy { id, store, slots: SlotTable::new(), requests, links, authorities, auth_ids }
    }

    /// Run a forwarded transaction with the single-node worker. Its inputs are cells of this
    /// instance and the initial permits it carries; `hints[i]` names a proxy to ask for input `i`.
    /// If another claimant has one of its capabilities, it stops.
    pub fn run<T: Task<S::Value> + Send + 'static>(
        &mut self,
        pool: &TrustedPool,
        task_id: TaskId,
        spec: TaskSpec,
        hints: Vec<Option<usize>>,
        body: T,
        initial: Tracked<IMap<ObjId, Permit>>,
    ) -> (handle: Option<PoolHandle<(T::Output, Tracked<TaskCompletion>)>>) where
        S: 'static,
        T::Output: Send + 'static,

        requires
            old(self).wf(),
            has_initial_permits(spec.view(), initial@, old(self).auth_ids()),
        ensures
            final(self).wf(),
            final(self).store_view() == old(self).store_view(),
            final(self).auth_ids() == old(self).auth_ids(),
            handle matches Some(handle) ==> ends_committed(
                handle,
                old(self).store_view(),
                old(self).auth_ids(),
                spec.view(),
                body,
            ),
    {
        // `update_with_fetched` writes with this task id.
        if task_id == TaskId::MAX {
            return None;
        }
        proof {
            use_type_invariant(&spec);
        }
        let inputs = spec.into_vec();
        let mut cells = TaskCells {
            prior_cells: Vec::new(),
            next_cells: Vec::new(),
            prior_take_caps: Tracked(Seq::tracked_empty()),
            initial_permits: initial,
            next_publish_caps: Tracked(Seq::tracked_empty()),
        };
        let ghost mut ids = IMap::<ObjKey, InstanceId>::empty();
        let mut i = 0;
        while i < inputs.len()
            invariant
                i <= inputs.len(),
                task_spec_well_formed(inputs@),
                self.wf(),
                has_initial_permits(inputs@, initial@, self.auth_ids@),
                cells.matches(inputs@.take(i as int), self.auth_ids@, ids, self.store.id()),
            decreases inputs.len() - i,
        {
            let (obj, version) = inputs[i];
            if version.value == INITIAL_VERSION {
                cells.prior_cells.push(PriorCell::Initial(Ghost((obj, self.auth_ids@[obj]))));
                proof {
                    cells.prior_take_caps.borrow_mut().tracked_push(None);
                }
            } else {
                let Some((cell, Tracked(cap))) = self.slots.claim_take(
                    (obj, version),
                    self.auth_ids,
                    Ghost(self.store.id()),
                ) else {
                    return None;
                };
                if let Some(Some(to)) = hints.get(i) {
                    if *to < self.requests.len() {
                        self.requests[*to].send(Request { obj, version, from: self.id });
                    }
                }
                proof {
                    ids = ids.insert((obj, version), cell.inst_id());
                    cells.prior_take_caps.borrow_mut().tracked_push(Some(cap));
                }
                cells.prior_cells.push(PriorCell::Predecessor(cell));
            }
            let Some((cell, Tracked(cap))) = self.slots.claim_publish(
                (obj, version.next_exec()),
                self.auth_ids,
                Ghost(self.store.id()),
            ) else {
                return None;
            };
            cells.next_cells.push(cell);
            proof {
                cells.next_publish_caps.borrow_mut().tracked_push(cap);
            }
            i += 1;
        }
        let tracked handles = collect_authority_handles(
            inputs@,
            &self.authorities.borrow().handles,
        );
        let (store, auth_ids) = (self.store.clone(), self.auth_ids);
        let worker = move || -> (future: LocalFuture<(T::Output, Tracked<TaskCompletion>)>)
            ensures
                forall|out: (T::Output, Tracked<TaskCompletion>)| #[trigger]
                    future.predicate(out) ==> out.0 == body.semantics(
                        store.values_at(auth_ids@, declared_versions(inputs@)),
                    ).result && committed(
                        *store,
                        auth_ids@,
                        declared_versions(inputs@),
                        |state| body.semantics(state),
                    ),
            {
                LocalFuture::new(
                    run_registered_task(
                        store,
                        task_id,
                        inputs,
                        cells,
                        Tracked(handles),
                        auth_ids,
                        Ghost(ids),
                        body,
                    ),
                )
            };
        Some(pool.submit(worker))
    }

    /// Relay the requested slot's permit to proxy `request.from` once this instance has it. An
    /// unknown proxy, or a slot whose take capability has a claimant, stops the request.
    pub fn request(&mut self, pool: &TrustedPool, request: Request) where S: 'static
        requires
            old(self).wf(),
            old(self).auth_ids().contains_key(request.obj),
        ensures
            final(self).wf(),
            final(self).store_view() == old(self).store_view(),
            final(self).auth_ids() == old(self).auth_ids(),
    {
        if request.from >= self.links.len() {
            return;
        }
        let Some((cell, cap)) = self.slots.claim_take(
            (request.obj, request.version),
            self.auth_ids,
            Ghost(self.store.id()),
        ) else {
            return;
        };
        let (store, links, auth_ids) = (self.store.clone(), self.links.clone(), self.auth_ids);
        let tracked authority = self.authorities.borrow().handles.tracked_borrow(
            request.obj,
        ).clone();
        let job = move || -> (future: LocalFuture<()>)
            {
                LocalFuture::new(
                    send_slot(store, cell, cap, links, Tracked(authority), request, auth_ids),
                )
            };
        pool.submit_detached(job);
    }

    /// Update this instance with a received slot's value and release its permit into the slot's
    /// cell. A slot whose publish capability has a claimant drops the message.
    pub fn reply(&mut self, message: Message<S::Value>)
        requires
            old(self).wf(),
            carries(old(self).store_view(), old(self).auth_ids(), message),
        ensures
            final(self).wf(),
            final(self).store_view() == old(self).store_view(),
            final(self).auth_ids() == old(self).auth_ids(),
    {
        let Some((cell, cap)) = self.slots.claim_publish(
            (message.obj, message.version),
            self.auth_ids,
            Ghost(self.store.id()),
        ) else {
            return;
        };
        let slot = RemoteSlot::<S> {
            link: &self.links[self.id],
            obj: message.obj,
            version: message.version,
            authority: Tracked(self.authorities.borrow().handles.tracked_borrow(message.obj)),
        };
        relay(&slot, message, &*cell, cap, &*self.store);
    }

    /// The event's own condition: it names no slot of the table and no earlier event.
    pub open spec fn event_ok<T>(&self, event: Event<S::Value, T>) -> bool {
        match event {
            Event::Transaction { spec, initial, .. } => has_initial_permits(
                spec.view(),
                initial@,
                self.auth_ids(),
            ),
            Event::Request(request) => self.auth_ids().contains_key(request.obj),
            Event::Reply(message) => carries(self.store_view(), self.auth_ids(), message),
        }
    }

    /// Handle `events` in their arrival order. Each transaction that gets a handle commits.
    pub fn deliver<T: Task<S::Value> + Send + 'static>(
        &mut self,
        pool: &TrustedPool,
        events: Vec<Event<S::Value, T>>,
    ) -> (handles: Vec<Option<PoolHandle<(T::Output, Tracked<TaskCompletion>)>>>) where
        S: 'static,
        T::Output: Send + 'static,

        requires
            old(self).wf(),
            forall|i: int| 0 <= i < events.len() ==> old(self).event_ok(#[trigger] events[i]),
        ensures
            final(self).wf(),
            final(self).store_view() == old(self).store_view(),
            final(self).auth_ids() == old(self).auth_ids(),
            handles.len() == events.len(),
            forall|i: int|
                0 <= i < events.len() ==> (#[trigger] handles[i] matches Some(handle)
                    ==> events[i] matches Event::Transaction { spec, body, .. } && ends_committed(
                    handle,
                    old(self).store_view(),
                    old(self).auth_ids(),
                    spec.view(),
                    body,
                )),
    {
        let mut handles = Vec::new();
        for event in arrival: events.into_iter()
            invariant
                self.wf(),
                self.store_view() == old(self).store_view(),
                self.auth_ids() == old(self).auth_ids(),
                forall|i: int| 0 <= i < events.len() ==> old(self).event_ok(#[trigger] events[i]),
                handles.len() == arrival.index(),
                forall|i: int|
                    0 <= i < handles.len() ==> (#[trigger] handles[i] matches Some(handle)
                        ==> events[i] matches Event::Transaction { spec, body, .. }
                        && ends_committed(
                        handle,
                        old(self).store_view(),
                        old(self).auth_ids(),
                        spec.view(),
                        body,
                    )),
        {
            handles.push(
                match event {
                    Event::Transaction { task_id, spec, hints, body, initial } => self.run(
                        pool,
                        task_id,
                        spec,
                        hints,
                        body,
                        initial,
                    ),
                    Event::Request(request) => {
                        self.request(pool, request);
                        None
                    },
                    Event::Reply(message) => {
                        self.reply(message);
                        None
                    },
                },
            );
        }
        handles
    }
}

/// Wait for the cell's permit, then relay it to the proxy that asked. An absent value sends nothing.
async fn send_slot<S: CommitStore>(
    store: Arc<StoreHandle<S, ReadWrite>>,
    cell: Arc<AuthorityCell>,
    cap: Tracked<AuthorityProtocol::take_cap>,
    links: Arc<Vec<Link<Message<S::Value>>>>,
    authority: Tracked<Arc<ObjInvariant>>,
    request: Request,
    auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
)
    requires
        cap@.instance_id() == cell.inst_id(),
        cap@.value(),
        cell_of(*cell, (request.obj, request.version), auth_ids@, store.id()),
        auth_ids@.contains_key(request.obj),
        authority@.constant() == (request.obj, auth_ids@[request.obj]),
        request.from < links.len(),
        forall|message: Message<S::Value>| #[trigger]
            links[request.from as int].predicate(message) <== carries(*store, auth_ids@, message),
{
    let ready = cell.wait(cap).await ;
    let slot = RemoteSlot::<S> {
        link: &links[request.from],
        obj: request.obj,
        version: request.version,
        authority: Tracked(authority.borrow()),
    };
    relay(&*cell, ready, &slot, (), &*store);
}

} // verus!
