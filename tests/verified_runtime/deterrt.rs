//! Exercise the same generic submission function with local and proxy allocation.
use super::proxy_e2e::{setup, Step, TwoProxies};
use crate::framework::store::{CommitStore, StoreHandle};
use crate::framework::types::*;
use crate::proxy::Forwarded;
use crate::verified_rt::deterrt::spawn;
use crate::verified_rt::{InMemoryStore, Local, TaskSpec, TrustedPool};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// The shell supplies initial bytes and drives transport. Allocation and execution use the
/// actual backends. Joining the last task first checks that dependency waits yield the worker.
#[verifier::external_body]
pub fn run() -> bool {
    let x = ObjId { id: 1 };
    let spec = |offset|
        TaskSpec::try_new(vec![(x, SeqNum { value: INITIAL_VERSION + offset })]).unwrap();
    let body = |doubles| Step { x, doubles };

    let pool = TrustedPool::new(1);
    let raw = InMemoryStore::new();
    raw.store_apply(0, &[(x, 10)]);
    let store = Arc::new(StoreHandle::new(raw));
    let mut local = Local::new(store.clone(), &vec![x]);
    let id = local.next_task_id().unwrap();
    let h1 = spawn(&mut local, &pool, spec(0), id, body(false)).unwrap();
    let id = local.next_task_id().unwrap();
    let h2 = spawn(&mut local, &pool, spec(1), id, body(true)).unwrap();
    let id = local.next_task_id().unwrap();
    let h3 = spawn(&mut local, &pool, spec(2), id, body(false)).unwrap();
    let id = local.next_task_id().unwrap();
    let h4 = spawn(&mut local, &pool, spec(3), id, body(true)).unwrap();
    let r4 = h4.join().unwrap();
    let local_results = [h1.join().unwrap(), h2.join().unwrap(), h3.join().unwrap(), r4];
    pool.shutdown();
    let local_ok = local_results == [10, 11, 22, 23] && store.read(&x) == Some(46);

    let pool = TrustedPool::new(1);
    let a = InMemoryStore::new();
    let b = InMemoryStore::new();
    a.store_apply(0, &[(x, 10)]);
    b.store_apply(0, &[(x, 10)]);
    let a = Arc::new(StoreHandle::new(a));
    let TwoProxies { mut pa, mut pb, requests, links, initial, .. } = setup(a.clone(), b, x);
    let forwarded = |task_id, hints|
        Forwarded { task_id, hints, initial: Tracked(IMap::tracked_empty()) };
    // Placement is A -> B -> A -> A. Submit consumers before their producers.
    let h4 = spawn(&mut pa, &pool, spec(3), forwarded(4, Vec::new()), body(true)).unwrap();
    let h3 = spawn(&mut pa, &pool, spec(2), forwarded(3, vec![Some(1)]), body(false)).unwrap();
    let h2 = spawn(&mut pb, &pool, spec(1), forwarded(2, vec![Some(0)]), body(true)).unwrap();
    pa.request(&pool, requests[0].receive());
    pb.request(&pool, requests[1].receive());
    let h1 = spawn(
        &mut pa,
        &pool,
        spec(0),
        Forwarded { task_id: 1, hints: Vec::new(), initial },
        body(false),
    ).unwrap();
    pb.reply(links[1].receive());
    pa.reply(links[0].receive());
    let r4 = h4.join().unwrap();
    let remote_results = [h1.join().unwrap(), h2.join().unwrap(), h3.join().unwrap(), r4];
    pool.shutdown();
    local_ok && remote_results == local_results && a.read(&x) == Some(46)
}

} // verus!
