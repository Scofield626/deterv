use deterrt::vdp::VersionedDependencyPassing;
use deterrt::{
    CommitStore, DeterRt, DeterTask, Error, InvocationId, Local, MemoryStore, ObjId, Planner,
    Remote, TaskView, TransferStore, INITIAL_VERSION,
};
use std::sync::Arc;
use std::time::Duration;
use tokio::time::timeout;

#[derive(Clone)]
struct Task {
    accesses: Vec<ObjId>,
    bump: Option<i64>,
}

impl Task {
    fn write(accesses: &[ObjId], bump: i64) -> Self {
        Self {
            accesses: accesses.to_vec(),
            bump: Some(bump),
        }
    }
    fn read(accesses: &[ObjId]) -> Self {
        Self {
            accesses: accesses.to_vec(),
            bump: None,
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

/// One caller for both runtimes. Register in order, dispatch in reverse, and join consumers
/// first. Every completion must still identify the exact assigned invocation and placement.
async fn run<S: CommitStore<Value = i64>, D: VersionedDependencyPassing>(
    runtime: &DeterRt<S, D>,
    planner: &mut Planner,
    placements: &[usize],
) -> Vec<i64> {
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
    let jobs: Vec<_> = tasks
        .into_iter()
        .zip(placements)
        .map(|(task, &worker)| planner.register(task, worker).unwrap())
        .collect();
    let mut handles = Vec::new();
    for job in jobs.into_iter().rev() {
        let plan = job.plan().clone();
        let handle = runtime.dispatch(job).unwrap();
        handles.push((plan, handle));
    }
    let mut outputs = vec![0; placements.len()];
    for (plan, handle) in handles {
        let completion = handle.join().await.unwrap();
        assert_eq!(completion.plan(), &plan);
        outputs[plan.invocation.sequence as usize] = completion.output;
    }
    outputs
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn placement_does_not_change_results() {
    timeout(Duration::from_secs(10), async {
        let (local, mut p) = Local::new(MemoryStore::new([(1, 10), (2, 100)]), &[1, 2, 3]).unwrap();
        let expected = vec![10, 100, 114, 114, 0, 119, 0, 229, 121, 103, 5];
        assert_eq!(run(&local, &mut p, &[0; 11]).await, expected);
        for offset in 0..12 {
            // Object 3 starts absent at worker 0.
            let (remote, mut p) = Remote::new(
                vec![
                    MemoryStore::new([(1, 10)]),
                    MemoryStore::new([(2, 100)]),
                    MemoryStore::new([]),
                ],
                &[(1, 0), (2, 1), (3, 0)],
            )
            .unwrap();
            let placements: Vec<_> = (0..11).map(|i| (i * i + i * offset + offset) % 3).collect();
            assert_eq!(run(&remote, &mut p, &placements).await, expected);
        }
    })
    .await
    .unwrap();
}

type L = Local<MemoryStore<i64>>;
type R = Remote<MemoryStore<i64>>;

#[tokio::test]
async fn remote_fetch_can_arrive_before_the_producer_is_dispatched() {
    let (runtime, mut planner) = R::new(
        vec![MemoryStore::new([(1, 10)]), MemoryStore::new([])],
        &[(1, 0)],
    )
    .unwrap();
    let first = planner.register(Task::write(&[1], 1), 0).unwrap();
    let second = planner.register(Task::read(&[1]), 1).unwrap();
    let waiting = runtime.dispatch(second).unwrap();
    let mut joined = Box::pin(waiting.join());
    assert!(timeout(Duration::from_millis(20), &mut joined)
        .await
        .is_err());
    let producer = runtime.dispatch(first).unwrap();
    assert_eq!(producer.join().await.unwrap().output, 10);
    assert_eq!(
        timeout(Duration::from_secs(1), joined)
            .await
            .unwrap()
            .unwrap()
            .output,
        11
    );
}

#[test]
fn planner_assigns_per_object_successors_and_rejects_without_advancing() {
    let (_, mut planner) = L::new(MemoryStore::new([]), &[1, 2]).unwrap();
    let first = planner.register(Task::read(&[1]), 0).unwrap();
    assert_eq!(first.plan().invocation.sequence, 0);
    assert!(matches!(
        planner.register(Task::read(&[1, 1]), 0),
        Err(Error::DuplicateObject(1))
    ));
    assert!(matches!(
        planner.register(Task::read(&[1, 9]), 0),
        Err(Error::UnknownObject(9))
    ));
    assert!(matches!(
        planner.register(Task::read(&[1]), 1),
        Err(Error::UnknownWorker(1))
    ));
    let next = planner.register(Task::read(&[1, 2]), 0).unwrap();
    assert_eq!(next.plan().invocation.sequence, 1);
    let deps = &next.plan().dependencies;
    assert_eq!(
        (deps[0].input.version, deps[0].output.version),
        (INITIAL_VERSION + 1, INITIAL_VERSION + 2)
    );
    assert_eq!(
        (deps[1].input.version, deps[1].output.version),
        (INITIAL_VERSION, INITIAL_VERSION + 1)
    );
}

#[tokio::test]
async fn a_job_of_another_runtime_is_rejected() {
    let (_, mut planner) = L::new(MemoryStore::new([]), &[]).unwrap();
    let (other, _) = L::new(MemoryStore::new([]), &[]).unwrap();
    let job = planner.register(Task::read(&[]), 0).unwrap();
    assert!(matches!(other.dispatch(job), Err(Error::WrongRuntime)));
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

#[derive(Clone)]
struct ObservedStore(Arc<MemoryStore<i64>>);
impl CommitStore for ObservedStore {
    type Value = i64;
    fn read(&self, object: ObjId) -> Option<i64> {
        self.0.read(object)
    }
    fn apply(&self, id: InvocationId, writes: &[(ObjId, i64)]) {
        self.0.apply(id, writes);
    }
}
impl TransferStore for ObservedStore {
    fn remove(&self, object: ObjId) -> Option<i64> {
        self.0.remove(object)
    }
    fn install(&self, object: ObjId, value: Option<i64>) {
        self.0.install(object, value);
    }
}

#[tokio::test]
async fn an_undeclared_write_applies_nothing_and_does_not_block_successors() {
    let observed = ObservedStore(Arc::new(MemoryStore::new([(1, 10)])));
    let (runtime, mut planner) = Local::new(observed.clone(), &[1]).unwrap();
    let bad = planner.register(BadWrite, 0).unwrap();
    let next = planner.register(Task::read(&[1]), 0).unwrap();
    let bad = runtime.dispatch(bad).unwrap();
    let next = runtime.dispatch(next).unwrap();
    assert!(matches!(bad.join().await, Err(Error::UndeclaredAccess(2))));
    assert_eq!(next.join().await.unwrap().output, 10);
    assert_eq!(observed.read(2), None);
}

#[tokio::test]
async fn transfer_removes_source_state_and_overwrites_a_stale_destination_copy() {
    let a = ObservedStore(Arc::new(MemoryStore::new([(1, 10)])));
    let b = ObservedStore(Arc::new(MemoryStore::new([(1, -1)])));
    let (runtime, mut planner) = Remote::new(vec![a.clone(), b.clone()], &[(1, 0)]).unwrap();
    let job = planner.register(Task::read(&[1]), 1).unwrap();
    let handle = runtime.dispatch(job).unwrap();
    let completion = timeout(Duration::from_secs(1), handle.join())
        .await
        .unwrap()
        .unwrap();
    assert_eq!(completion.output, 10);
    assert_eq!(a.read(1), None);
    assert_eq!(b.read(1), Some(10));
}

#[tokio::test]
async fn remote_inputs_are_requested_together() {
    let [a, b, c] = [vec![(1, 10)], vec![(2, 20)], vec![]]
        .map(|values| ObservedStore(Arc::new(MemoryStore::new(values))));
    let (runtime, mut planner) = Remote::new(vec![a, b.clone(), c], &[(1, 0), (2, 1)]).unwrap();
    let producer = planner.register(Task::write(&[1], 1), 0).unwrap();
    let consumer = planner.register(Task::read(&[1, 2]), 2).unwrap();
    let consumer = runtime.dispatch(consumer).unwrap();
    // Object 2 leaves worker 1 while object 1 still waits for its producer.
    let left = async {
        while b.read(2).is_some() {
            tokio::task::yield_now().await;
        }
    };
    timeout(Duration::from_secs(1), left).await.unwrap();
    runtime.dispatch(producer).unwrap().join().await.unwrap();
    assert_eq!(consumer.join().await.unwrap().output, 31);
}

type Entered = Arc<(std::sync::Mutex<usize>, std::sync::Condvar)>;

struct ConcurrentStore {
    values: MemoryStore<i64>,
    entered: Entered,
}

impl CommitStore for ConcurrentStore {
    type Value = i64;
    fn read(&self, object: ObjId) -> Option<i64> {
        self.values.read(object)
    }
    fn apply(&self, id: InvocationId, writes: &[(ObjId, i64)]) {
        let (count, changed) = &*self.entered;
        let mut entered = count.lock().unwrap();
        *entered += 1;
        changed.notify_all();
        let (entered, timeout) = changed
            .wait_timeout_while(entered, Duration::from_secs(3), |n| *n < 2)
            .unwrap();
        assert!(!timeout.timed_out(), "runtime serialized disjoint commits");
        drop(entered);
        self.values.apply(id, writes);
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn disjoint_tasks_can_commit_concurrently_on_one_worker() {
    type Rt = Local<ConcurrentStore>;
    let entered = Entered::default();
    let (runtime, mut p) = Rt::new(
        ConcurrentStore {
            values: MemoryStore::new([(1, 10), (2, 20)]),
            entered: entered.clone(),
        },
        &[1, 2],
    )
    .unwrap();
    let a = p.register(Task::write(&[1], 1), 0).unwrap();
    let b = p.register(Task::write(&[2], 1), 0).unwrap();
    let a = runtime.dispatch(a).unwrap();
    // The second commit starts only while the first is inside `apply`.
    let (count, changed) = &*entered;
    drop(
        changed
            .wait_while(count.lock().unwrap(), |n| *n < 1)
            .unwrap(),
    );
    let b = runtime.dispatch(b).unwrap();
    assert_eq!(a.join().await.unwrap().output, 10);
    assert_eq!(b.join().await.unwrap().output, 20);
}
