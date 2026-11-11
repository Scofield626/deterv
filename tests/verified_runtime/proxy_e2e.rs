//! Two proxies in one process: x starts at 10, T1 adds one at proxy 0, and T2 doubles at proxy 1.
//! T2 reads 11 and leaves 22, with the pessimistic worker on both instances.
use std::sync::Arc;

use crate::framework::permissions::{init_obj_invariant, Permit};
use crate::framework::spec::task::{Task, TaskOutput, TaskView};
use crate::framework::store::{holds_initial, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::proxy::{carries, has_initial_permits, Event, Proxy, Request};
use crate::verified_rt::vdc::declared_versions;
use crate::verified_rt::{Authorities, InMemoryStore, TaskSpec, TrustedPool};
use crate::versioned_dependency::link::Link;
use crate::versioned_dependency::Message;
use vstd::prelude::*;

verus! {

/// Return `x`'s value, or 0 if it is absent or at least 100, and write it plus one, or its double.
pub struct Step {
    pub x: ObjId,
    pub doubles: bool,
}

impl Task<u64> for Step {
    type Output = u64;

    open spec fn semantics(&self, state: IMap<ObjId, u64>) -> TaskOutput<u64, u64> {
        let read = match state.get(self.x) {
            Some(value) if value < 100 => value,
            _ => 0,
        };
        let next = if self.doubles {
            2 * read
        } else {
            read + 1
        };
        TaskOutput { result: read, writes: seq![(self.x, next as u64)] }
    }

    fn run<View: TaskView<u64>>(&self, view: &mut View) -> (out: (u64, Vec<(ObjId, u64)>)) {
        let read = match view.get(self.x) {
            Some(value) if value < 100 => value,
            _ => 0,
        };
        let next = if self.doubles {
            2 * read
        } else {
            read + 1
        };
        let mut writes = Vec::new();
        writes.push((self.x, next));
        (read, writes)
    }
}

/// Two proxies whose instances start with the same contents, the second one's instance, their
/// links, and x's initial permit.
#[verifier::reject_recursive_types(S)]
pub struct TwoProxies<S: CommitStore> {
    pub a: Proxy<S>,
    pub b: Proxy<S>,
    pub store_b: Arc<StoreHandle<S, ReadWrite>>,
    pub requests: Arc<Vec<Link<Request>>>,
    pub links: Arc<Vec<Link<Message<S::Value>>>>,
    pub initial: Tracked<IMap<ObjId, Permit>>,
}

pub fn setup<S: CommitStore>(a: Arc<StoreHandle<S, ReadWrite>>, other: S, x: ObjId) -> (out:
    TwoProxies<S>)
    requires
        holds_initial(a.id()),
    ensures
        out.a.wf(),
        out.b.wf(),
        out.a.store_view() == *a,
        out.b.store_view() == *out.store_b,
        out.a.auth_ids() == out.b.auth_ids(),
        out.a.auth_ids().contains_key(x),
        out.requests.len() == out.links.len() == 2,
        has_initial_permits(
            seq![(x, SeqNum { value: INITIAL_VERSION })],
            out.initial@,
            out.a.auth_ids(),
        ),
        forall|request: Request| #[trigger]
            out.requests[0].predicate(request) ==> out.a.auth_ids().contains_key(request.obj),
        forall|message: Message<S::Value>| #[trigger]
            out.links[1].predicate(message) ==> carries(*out.store_b, out.b.auth_ids(), message),
        forall|auth_id: AuthorityId, obj: ObjId, version: SeqNum| #[trigger]
            out.store_b.value_at(auth_id, obj, version) == a.value_at(auth_id, obj, version),
{
    let tracked (authority, permit) = init_obj_invariant(x, SeqNum { value: INITIAL_VERSION }, 0);
    let ghost auth_ids = IMap::<ObjId, AuthorityId>::empty().insert(x, permit.auth_id);
    let tracked mut authorities = Authorities { handles: IMap::tracked_empty() };
    let tracked mut initial = IMap::<ObjId, Permit>::tracked_empty();
    proof {
        authorities.handles.tracked_insert(x, Arc::new(authority));
        initial.tracked_insert(x, permit);
    }
    let store_b = Arc::new(a.genesis(other, Ghost(auth_ids)));
    let mut requests = Vec::new();
    requests.push(Link::new(Ghost(|request: Request| auth_ids.contains_key(request.obj))));
    requests.push(Link::new(Ghost(|request: Request| auth_ids.contains_key(request.obj))));
    let mut links = Vec::new();
    links.push(Link::new(Ghost(|message: Message<S::Value>| carries(*a, auth_ids, message))));
    links.push(Link::new(Ghost(|message: Message<S::Value>| carries(*a, auth_ids, message))));
    let (requests, links) = (Arc::new(requests), Arc::new(links));
    let authorities: Arc<Tracked<Authorities>> = Arc::new(Tracked(authorities));
    let ids = Ghost(auth_ids);
    let pa = Proxy::new(0, a, requests.clone(), links.clone(), authorities.clone(), ids);
    let pb = Proxy::new(1, store_b.clone(), requests.clone(), links.clone(), authorities, ids);
    TwoProxies { a: pa, b: pb, store_b, requests, links, initial: Tracked(initial) }
}

fn access(x: ObjId, version: u64) -> (spec: Option<TaskSpec>)
    ensures
        spec matches Some(spec) ==> spec.view() == seq![(x, SeqNum { value: version })],
{
    let mut access = Vec::new();
    access.push((x, SeqNum { value: version }));
    TaskSpec::try_new(access)
}

/// T2 arrives first with the hint that proxy 0 has its input, then its request, T1, and the reply.
pub fn t1_then_t2<S: CommitStore<Value = u64> + 'static>(
    pool: &TrustedPool,
    a: Arc<StoreHandle<S, ReadWrite>>,
    other: S,
    x: ObjId,
) -> (out: Option<(u64, Arc<StoreHandle<S, ReadWrite>>, Ghost<AuthorityId>)>)
    requires
        holds_initial(a.id()),
        forall|auth_id: AuthorityId| #[trigger]
            a.value_at(auth_id, x, SeqNum { value: INITIAL_VERSION }) == Some(10u64),
    ensures
        out matches Some((read, b, auth_id)) ==> read == 11 && b.value_at(
            auth_id@,
            x,
            SeqNum { value: (INITIAL_VERSION + 2) as u64 },
        ) == Some(22u64),
{
    let TwoProxies { a: mut pa, b: mut pb, store_b: b, requests, links, initial } = setup(
        a,
        other,
        x,
    );
    let ghost auth_ids = pa.auth_ids();
    let (Some(first), Some(second)) = (
        access(x, INITIAL_VERSION),
        access(x, INITIAL_VERSION + 1),
    ) else {
        return None;
    };
    let mut hints = Vec::new();
    hints.push(Some(0));
    let Some(h2) = pb.run(
        pool,
        2,
        second,
        hints,
        Step { x, doubles: true },
        Tracked(IMap::tracked_empty()),
    ) else {
        return None;
    };
    pa.request(pool, requests[0].receive());
    let Some(h1) = pa.run(pool, 1, first, Vec::new(), Step { x, doubles: false }, initial) else {
        return None;
    };
    pb.reply(links[1].receive());
    let (Ok(_), Ok(out)) = (h1.join(), h2.join()) else {
        return None;
    };
    proof {
        let read1 = declared_versions(first.view());
        let read2 = declared_versions(second.view());
        // T1 reads 10 at proxy 0 and leaves 11 there.
        let a = pa.store_view();
        assert(a.values_at(auth_ids, read1.map_values(|v: SeqNum| v.next_spec())).get(x) == Some(
            11u64,
        ));
        // T2 reads 11 at proxy 1 and leaves 22 there.
        assert(b.values_at(auth_ids, read2.map_values(|v: SeqNum| v.next_spec())).get(x) == Some(
            22u64,
        ));
    }
    Some((out.0, b, Ghost(auth_ids[x])))
}

/// A request for T2's input reaches T2's own proxy before T2, as a wrong hint sends it. The
/// request has the slot's take capability, so T2 stops.
pub fn second_claimant<S: CommitStore<Value = u64> + 'static>(
    pool: &TrustedPool,
    a: Arc<StoreHandle<S, ReadWrite>>,
    other: S,
    x: ObjId,
) -> (stopped: bool)
    requires
        holds_initial(a.id()),
{
    let TwoProxies { b: mut pb, .. } = setup(a, other, x);
    let Some(second) = access(x, INITIAL_VERSION + 1) else {
        return false;
    };
    pb.request(pool, Request { obj: x, version: SeqNum { value: INITIAL_VERSION + 1 }, from: 0 });
    pb.run(
        pool,
        2,
        second,
        Vec::new(),
        Step { x, doubles: true },
        Tracked(IMap::tracked_empty()),
    ).is_none()
}

/// Unverified shell: a pool, a `new` instance, and another store, both with x = 10.
#[verifier::external_body]
fn start(x: ObjId) -> (
    TrustedPool,
    Arc<StoreHandle<InMemoryStore<u64>, ReadWrite>>,
    InMemoryStore<u64>,
) {
    let (a, b) = (InMemoryStore::new(), InMemoryStore::new());
    a.store_apply(0, &[(x, 10)]);
    b.store_apply(0, &[(x, 10)]);
    (TrustedPool::new(2), Arc::new(StoreHandle::new(a)), b)
}

/// Unverified shell: deliver each batch of events to its proxy, in order, then check both results
/// and both stores. Event 0 is T1 at proxy 0, 1 is T2 at proxy 1 with the hint that proxy 0 has
/// its input, 2 is the request proxy 0 receives, and 3 is the reply proxy 1 receives.
#[verifier::external_body]
fn arrive(batches: &[&[u8]]) -> bool {
    let x = ObjId { id: 1 };
    let (pool, a, other) = start(x);
    let TwoProxies { a: mut pa, b: mut pb, store_b: b, requests, links, initial } = setup(
        a.clone(),
        other,
        x,
    );
    let mut initial = Some(initial);
    let mut handles = [None, None];
    for batch in batches {
        let at = (batch[0] % 2) as usize;
        let events = batch.iter().map(
            |event|
                match event {
                    0 => Event::Transaction {
                        task_id: 1,
                        spec: access(x, INITIAL_VERSION).unwrap(),
                        hints: vec![None],
                        body: Step { x, doubles: false },
                        initial: initial.take().unwrap(),
                    },
                    1 => Event::Transaction {
                        task_id: 2,
                        spec: access(x, INITIAL_VERSION + 1).unwrap(),
                        hints: vec![Some(0)],
                        body: Step { x, doubles: true },
                        initial: Tracked(IMap::tracked_empty()),
                    },
                    2 => Event::Request(requests[0].receive()),
                    _ => Event::Reply(links[1].receive()),
                },
        ).collect();
        let proxy = if at == 0 {
            &mut pa
        } else {
            &mut pb
        };
        for handle in proxy.deliver(&pool, events).into_iter().flatten() {
            handles[at] = Some(handle);
        }
    }
    let [h1, h2] = handles;
    let read1 = h1.unwrap().join().map(|out| out.0);
    let read2 = h2.unwrap().join().map(|out| out.0);
    pool.shutdown();
    read1 == Ok(10) && read2 == Ok(11) && a.read(&x) == Some(11) && b.read(&x) == Some(22)
}

/// The verified order, the second claimant, then every order in which a request follows its
/// transaction and a reply follows the request and T1; proxy 0 also gets two events as one batch.
#[verifier::external_body]
pub fn run_proxy_e2e() -> bool {
    let x = ObjId { id: 1 };
    let (pool, a, other) = start(x);
    let verified = match t1_then_t2(&pool, a, other, x) {
        Some((read, b, _)) => read == 11 && b.read(&x) == Some(22),
        None => false,
    };
    pool.shutdown();
    // The request's job waits for a permit that never arrives, so this pool cannot shut down.
    let (pool, a, other) = start(x);
    let stopped = second_claimant(&pool, a, other, x);
    let orders: [&[&[u8]]; 5] = [
        &[&[1], &[2], &[0], &[3]],
        &[&[1], &[0], &[2], &[3]],
        &[&[0], &[1], &[2], &[3]],
        &[&[1], &[2, 0], &[3]],
        &[&[1], &[0, 2], &[3]],
    ];
    verified && stopped && orders.into_iter().all(arrive)
}

} // verus!
