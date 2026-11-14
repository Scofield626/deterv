use deterrt::{
    CommitStore, Completion, DeterRt, DeterTask, Error, Local, MemoryStore, ObjId, ObjectVersion,
    Placement, ProxyInfo, Remote, TaskHandle, TaskView, Version, Wire, INITIAL_VERSION,
};
use serde::{Deserialize, Serialize};
use std::net::{SocketAddr, TcpListener};
use std::sync::atomic::{AtomicU16, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use tokio::time::timeout;

#[derive(Serialize, Deserialize)]
struct Task {
    accesses: Vec<ObjId>,
    bump: Option<i64>,
    /// The body runs once the test releases `HOLD`.
    held: bool,
}

static HOLD: Mutex<Option<std::sync::mpsc::Receiver<()>>> = Mutex::new(None);

impl Task {
    fn write(accesses: &[ObjId], bump: i64) -> Self {
        Self {
            accesses: accesses.to_vec(),
            bump: Some(bump),
            held: false,
        }
    }
    fn read(accesses: &[ObjId]) -> Self {
        Self {
            bump: None,
            ..Self::write(accesses, 0)
        }
    }
}

impl DeterTask for Task {
    type Value = i64;
    type Output = i64;
    fn accesses(&self) -> &[ObjId] {
        &self.accesses
    }
    fn execute(&self, view: &TaskView<'_, i64>) -> (i64, Vec<(ObjId, i64)>) {
        if self.held {
            let hold = HOLD.lock().unwrap().take().unwrap();
            // Block outside the runtime, so tasks queued on this thread can run elsewhere.
            tokio::task::block_in_place(|| hold.recv().unwrap());
        }
        let sum = self
            .accesses
            .iter()
            .map(|&obj| view.get(obj).unwrap_or(0))
            .sum();
        let writes = match self.bump {
            Some(bump) => vec![(self.accesses[0], sum + bump)],
            None => vec![],
        };
        (sum, writes)
    }
}

/// Every store starts with these objects. Object 3 starts absent.
fn genesis() -> Arc<MemoryStore<i64>> {
    Arc::new(MemoryStore::new([(1, 10), (2, 100)]))
}

/// A free local port below the ephemeral range, so no outgoing connection takes it before its
/// server binds. Each test process starts at its own offset.
fn address() -> SocketAddr {
    static NEXT: AtomicU16 = AtomicU16::new(0);
    let base = 10_000 + (std::process::id() % 200) as u16 * 100;
    loop {
        let port = base + NEXT.fetch_add(1, Ordering::Relaxed);
        if let Ok(listener) = TcpListener::bind(("127.0.0.1", port)) {
            return listener.local_addr().unwrap();
        }
    }
}

/// Start a worker on each store at fresh local addresses, and connect a dispatcher to them.
fn remote<T: DeterTask<Value = i64> + Wire>(
    stores: &[Arc<MemoryStore<i64>>],
    placement: Placement,
) -> Remote<MemoryStore<i64>, T>
where
    T::Output: Wire,
{
    let workers: Vec<_> = stores
        .iter()
        .map(|_| ProxyInfo {
            listen_proxy_address: address(),
            listen_primary_address: address(),
        })
        .collect();
    for (id, store) in stores.iter().enumerate() {
        Remote::<_, T>::serve(id, store.clone(), &workers);
    }
    Remote::new(&workers, placement)
}

fn at(object: ObjId, version: Version) -> ObjectVersion {
    ObjectVersion { object, version }
}

/// A missing signal fails the test at this deadline instead of hanging it.
async fn join<T: DeterTask>(
    runtime: &impl DeterRt<T>,
    handle: TaskHandle<T>,
) -> Result<Completion<T>, Error> {
    let completion = timeout(Duration::from_secs(5), runtime.join(handle)).await;
    completion.expect("the task did not complete")
}

/// One caller for both runtimes. Dispatch in log order and join consumers first.
async fn run<R: DeterRt<Task>>(runtime: &mut R) -> Vec<i64> {
    let tasks = [
        Task::write(&[1], 1),
        Task::write(&[2], 3),
        Task::write(&[1, 2], 0),
        Task::read(&[1]),
        Task::write(&[3], 5),
        Task::write(&[1, 3], 2),
        Task::read(&[]),
        Task::read(&[1, 2, 3]),
        Task::read(&[1]),
        Task::read(&[2]),
        Task::read(&[3]),
    ];
    let handles: Vec<_> = tasks
        .into_iter()
        .map(|task| runtime.dispatch(task).unwrap())
        .collect();
    let mut outputs = vec![0; handles.len()];
    for (position, handle) in handles.into_iter().enumerate().rev() {
        let completion = join(&*runtime, handle).await.unwrap();
        assert_eq!(completion.plan.invocation, position as u64);
        outputs[position] = completion.output;
    }
    outputs
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn placement_does_not_change_results() {
    let expected = vec![10, 100, 114, 114, 0, 119, 0, 229, 121, 103, 5];
    assert_eq!(run(&mut Local::new(genesis())).await, expected);
    for placement in [Placement::RoundRobin, Placement::MostInputs] {
        for workers in 1..=4 {
            let stores: Vec<_> = (0..workers).map(|_| genesis()).collect();
            let mut remote = remote(&stores, placement);
            assert_eq!(run(&mut remote).await, expected);
        }
    }
}

#[tokio::test]
async fn versions_advance_per_object_and_a_rejected_task_takes_no_log_position() {
    let mut runtime = Local::new(genesis());
    let first = runtime.dispatch(Task::read(&[1])).unwrap();
    assert_eq!(join(&runtime, first).await.unwrap().plan.invocation, 0);
    assert!(matches!(
        runtime.dispatch(Task::read(&[1, 1])),
        Err(Error::DuplicateObject(1))
    ));
    let next = runtime.dispatch(Task::read(&[1, 2])).unwrap();
    let next = join(&runtime, next).await.unwrap();
    assert_eq!(next.plan.invocation, 1);
    let deps = &next.plan.dependencies;
    assert_eq!(
        (deps[0].input, deps[0].output),
        (at(1, INITIAL_VERSION + 1), at(1, INITIAL_VERSION + 2))
    );
    assert_eq!(
        (deps[1].input, deps[1].output),
        (at(2, INITIAL_VERSION), at(2, INITIAL_VERSION + 1))
    );
}

#[tokio::test]
async fn round_robin_takes_turns_and_most_inputs_follows_the_producers() {
    for (placement, expected) in [
        (Placement::RoundRobin, [0, 1, 2, 0, 1]),
        (Placement::MostInputs, [0, 1, 0, 1, 0]),
    ] {
        let mut runtime = remote(&[genesis(), genesis(), genesis()], placement);
        let tasks = [
            Task::write(&[1], 1),
            Task::write(&[2], 1),
            Task::read(&[1]),
            Task::read(&[1, 2]),
            Task::read(&[]),
        ];
        let mut plans = Vec::new();
        for task in tasks {
            let handle = runtime.dispatch(task).unwrap();
            let completion = join(&runtime, handle).await.unwrap();
            plans.push(completion.plan.clone());
        }
        assert_eq!(plans.iter().map(|p| p.worker).collect::<Vec<_>>(), expected);
        // The fourth task names the worker that produced each input, unless it is its own.
        let sources: Vec<_> = plans[3].dependencies.iter().map(|d| d.source).collect();
        match placement {
            Placement::RoundRobin => assert_eq!(sources, [Some(2), Some(1)]),
            Placement::MostInputs => assert_eq!(sources, [Some(0), None]),
        }
    }
}

#[tokio::test]
#[should_panic(expected = "tasks are sent in log order")]
async fn a_plan_is_not_sent_before_an_earlier_one() {
    let mut runtime = Local::new(genesis());
    let (first, second) = (Task::read(&[1]), Task::read(&[1]));
    let _earlier = runtime.assign_versions(&first).unwrap();
    let later = runtime.assign_versions(&second).unwrap();
    let _ = runtime.send(later, second);
}

struct BadWrite;
impl DeterTask for BadWrite {
    type Value = i64;
    type Output = ();
    fn accesses(&self) -> &[ObjId] {
        &[1]
    }
    fn execute(&self, _: &TaskView<'_, i64>) -> ((), Vec<(ObjId, i64)>) {
        ((), vec![(1, 99), (2, 99)])
    }
}

#[tokio::test]
async fn an_undeclared_write_applies_nothing_and_does_not_block_successors() {
    let store = genesis();
    let mut runtime = Local::new(store.clone());
    let bad = runtime.dispatch(BadWrite).unwrap();
    let next = runtime.dispatch(Task::read(&[1])).unwrap();
    assert!(matches!(
        join(&runtime, bad).await,
        Err(Error::UndeclaredAccess(2))
    ));
    assert_eq!(join(&runtime, next).await.unwrap().output, 10);
    assert_eq!(store.read(1), (INITIAL_VERSION + 2, Some(10)));
    assert_eq!(store.read(2), (INITIAL_VERSION, Some(100)));
}

#[derive(Serialize, Deserialize)]
struct Panic;
impl DeterTask for Panic {
    type Value = i64;
    type Output = ();
    fn accesses(&self) -> &[ObjId] {
        &[1]
    }
    fn execute(&self, _: &TaskView<'_, i64>) -> ((), Vec<(ObjId, i64)>) {
        panic!("the body panics")
    }
}

#[tokio::test]
async fn a_panicking_task_fails_its_join() {
    let mut local = Local::new(genesis());
    let failed = local.dispatch(Panic).unwrap();
    assert_eq!(join(&local, failed).await.err(), Some(Error::TaskFailed));
    let mut remote = remote(&[genesis()], Placement::RoundRobin);
    let failed = remote.dispatch(Panic).unwrap();
    assert_eq!(join(&remote, failed).await.err(), Some(Error::TaskFailed));
}

#[tokio::test]
async fn a_task_whose_input_version_is_not_stored_is_skipped() {
    let store = genesis();
    store.commit(&[(at(1, 9), Some(0))]);
    let mut runtime = Local::new(store);
    let skipped = runtime.dispatch(Task::write(&[1], 1)).unwrap();
    let next = runtime.dispatch(Task::read(&[1])).unwrap();
    let missing = |version| Some(Error::MissingInput(at(1, version)));
    assert_eq!(
        join(&runtime, skipped).await.err(),
        missing(INITIAL_VERSION)
    );
    // The skipped task still signals; its successor fails the same check.
    assert_eq!(
        join(&runtime, next).await.err(),
        missing(INITIAL_VERSION + 1)
    );
}

#[tokio::test]
async fn a_transfer_copies_the_object_with_its_version() {
    let (a, b) = (genesis(), genesis());
    let mut runtime = remote(&[a.clone(), b.clone()], Placement::RoundRobin);
    let write = runtime.dispatch(Task::write(&[1], 1)).unwrap();
    let read = runtime.dispatch(Task::read(&[1])).unwrap();
    assert_eq!(join(&runtime, write).await.unwrap().output, 10);
    let read = join(&runtime, read).await.unwrap();
    assert_eq!(read.output, 11);
    assert_eq!(read.new_state, [(at(1, INITIAL_VERSION + 2), Some(11))]);
    // The source keeps its copy; the reader's worker holds the next version.
    assert_eq!(a.read(1), (INITIAL_VERSION + 1, Some(11)));
    assert_eq!(b.read(1), (INITIAL_VERSION + 2, Some(11)));
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn remote_inputs_are_requested_together_and_a_request_can_precede_production() {
    let stores = vec![genesis(), genesis(), genesis()];
    let consumer_store = stores[2].clone();
    let mut runtime = remote(&stores, Placement::RoundRobin);
    let (release, hold) = std::sync::mpsc::channel();
    *HOLD.lock().unwrap() = Some(hold);
    let held = Task {
        held: true,
        ..Task::write(&[1], 1)
    };
    let producer = runtime.dispatch(held).unwrap();
    let other = runtime.dispatch(Task::write(&[2], 1)).unwrap();
    let consumer = runtime.dispatch(Task::read(&[1, 2])).unwrap();
    // Object 2 arrives at the consumer's worker while object 1's producer is still running.
    let arrived = async {
        while consumer_store.read(2).0 == INITIAL_VERSION {
            tokio::task::yield_now().await;
        }
    };
    timeout(Duration::from_secs(5), arrived).await.unwrap();
    assert_eq!(consumer_store.read(1).0, INITIAL_VERSION);
    release.send(()).unwrap();
    join(&runtime, producer).await.unwrap();
    assert_eq!(join(&runtime, other).await.unwrap().output, 100);
    assert_eq!(join(&runtime, consumer).await.unwrap().output, 11 + 101);
}

type Entered = Arc<(std::sync::Mutex<usize>, std::sync::Condvar)>;

struct ConcurrentStore {
    values: MemoryStore<i64>,
    entered: Entered,
}

impl CommitStore for ConcurrentStore {
    type Value = i64;
    fn read(&self, object: ObjId) -> (Version, Option<i64>) {
        self.values.read(object)
    }
    fn commit(&self, objects: &[(ObjectVersion, Option<i64>)]) {
        let (count, changed) = &*self.entered;
        let mut entered = count.lock().unwrap();
        *entered += 1;
        changed.notify_all();
        let (entered, timeout) = changed
            .wait_timeout_while(entered, Duration::from_secs(3), |n| *n < 2)
            .unwrap();
        assert!(!timeout.timed_out(), "runtime serialized disjoint commits");
        drop(entered);
        self.values.commit(objects);
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn disjoint_tasks_can_commit_concurrently_on_one_worker() {
    let entered = Entered::default();
    let mut runtime = Local::new(Arc::new(ConcurrentStore {
        values: MemoryStore::new([(1, 10), (2, 100)]),
        entered: entered.clone(),
    }));
    let a = runtime.dispatch(Task::write(&[1], 1)).unwrap();
    // The second commit starts only while the first is inside `commit`.
    let (count, changed) = &*entered;
    drop(
        changed
            .wait_while(count.lock().unwrap(), |n| *n < 1)
            .unwrap(),
    );
    let b = runtime.dispatch(Task::write(&[2], 1)).unwrap();
    assert_eq!(join(&runtime, a).await.unwrap().output, 10);
    assert_eq!(join(&runtime, b).await.unwrap().output, 100);
}
