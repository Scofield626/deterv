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
async fn run<R: DeterRt<Task, Planner = Planner>>(
    runtime: &R,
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
        .map(|(task, &worker)| R::register(planner, task, worker).unwrap())
        .collect();
    let mut handles = Vec::new();
    for job in jobs.into_iter().rev() {
        let plan = job.plan().clone();
        let handle = runtime.dispatch(job).unwrap();
        assert_eq!(R::handle_plan(&handle), &plan);
        handles.push((plan, handle));
    }
    let mut outputs = vec![0; placements.len()];
    for (plan, handle) in handles {
        let completion = runtime.join(handle).await.unwrap();
        assert_eq!(completion.plan(), &plan);
        outputs[plan.invocation.sequence as usize] = completion.output;
    }
    outputs
}

#[tokio::test]
async fn local_and_remote_have_the_same_semantics_on_one_executor_thread() {
    timeout(Duration::from_secs(5), async {
        let (local, mut p) = Local::new(MemoryStore::new([(1, 10), (2, 100)]), &[1, 2, 3]).unwrap();
        let local_outputs = run(&local, &mut p, &[0; 11]).await;
        // Object 3 starts absent at worker 0; its first accessor is on worker 2.
        let (remote, mut p) = Remote::new(
            vec![
                MemoryStore::new([(1, 10)]),
                MemoryStore::new([(2, 100)]),
                MemoryStore::new([]),
            ],
            &[(1, 0), (2, 1), (3, 0)],
        )
        .unwrap();
        let remote_outputs = run(&remote, &mut p, &[0, 1, 1, 0, 2, 2, 1, 0, 0, 1, 2]).await;
        assert_eq!(
            local_outputs,
            vec![10, 100, 114, 114, 0, 119, 0, 229, 121, 103, 5]
        );
        assert_eq!(remote_outputs, local_outputs);
    })
    .await
    .unwrap();
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn placement_does_not_change_results() {
    timeout(Duration::from_secs(10), async {
        for offset in 0..12 {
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
            assert_eq!(
                run(&remote, &mut p, &placements).await,
                vec![10, 100, 114, 114, 0, 119, 0, 229, 121, 103, 5]
            );
        }
    })
    .await
    .unwrap();
}

type L = Local<MemoryStore<i64>>;
type R = Remote<MemoryStore<i64>>;

#[tokio::test]
async fn commit_does_not_make_a_dependency_ready_until_publication() {
    let (runtime, mut planner) = L::new(MemoryStore::new([(1, 10)]), &[1]).unwrap();
    let first = L::register(&mut planner, Task::write(&[1], 1), 0).unwrap();
    let second = L::register(&mut planner, Task::read(&[1]), 0).unwrap();
    let ready = L::acquire(runtime.worker(), first).await.unwrap();
    let committed = L::commit(runtime.worker(), ready.execute().unwrap()).unwrap();
    let waiting = runtime.dispatch(second).unwrap();
    let mut joined = Box::pin(runtime.join(waiting));
    assert!(timeout(Duration::from_millis(20), &mut joined)
        .await
        .is_err());
    let completion = L::publish(runtime.worker(), committed).unwrap();
    assert_eq!(completion.output, 10);
    assert_eq!(
        timeout(Duration::from_secs(1), joined)
            .await
            .unwrap()
            .unwrap()
            .output,
        11
    );
}

#[tokio::test]
async fn remote_fetch_can_arrive_before_the_producer_is_dispatched() {
    let (runtime, mut planner) = R::new(
        vec![MemoryStore::new([(1, 10)]), MemoryStore::new([])],
        &[(1, 0)],
    )
    .unwrap();
    let first = R::register(&mut planner, Task::write(&[1], 1), 0).unwrap();
    let second = R::register(&mut planner, Task::read(&[1]), 1).unwrap();
    let waiting = runtime.dispatch(second).unwrap();
    let mut joined = Box::pin(runtime.join(waiting));
    assert!(timeout(Duration::from_millis(20), &mut joined)
        .await
        .is_err());
    let producer = runtime.dispatch(first).unwrap();
    assert_eq!(
        <R as DeterRt<Task>>::join(&runtime, producer)
            .await
            .unwrap()
            .output,
        10
    );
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
    let first = L::register(&mut planner, Task::read(&[1]), 0).unwrap();
    assert_eq!(first.plan().invocation.sequence, 0);
    assert!(matches!(
        L::register(&mut planner, Task::read(&[1, 1]), 0),
        Err(Error::DuplicateObject(1))
    ));
    assert!(matches!(
        L::register(&mut planner, Task::read(&[1, 9]), 0),
        Err(Error::UnknownObject(9))
    ));
    assert!(matches!(
        L::register(&mut planner, Task::read(&[1]), 1),
        Err(Error::UnknownWorker(1))
    ));
    let next = L::register(&mut planner, Task::read(&[1, 2]), 0).unwrap();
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
async fn wrong_runtime_and_wrong_worker_are_rejected() {
    let (a, mut pa) = L::new(MemoryStore::new([]), &[]).unwrap();
    let (b, _) = L::new(MemoryStore::new([]), &[]).unwrap();
    let job = L::register(&mut pa, Task::read(&[]), 0).unwrap();
    assert!(matches!(b.dispatch(job), Err(Error::WrongRuntime)));
    let job = L::register(&mut pa, Task::read(&[]), 0).unwrap();
    let handle = a.dispatch(job).unwrap();
    assert!(matches!(
        <L as DeterRt<Task>>::join(&b, handle).await,
        Err(Error::WrongRuntime)
    ));

    let (r, mut p) = R::new(vec![MemoryStore::new([]), MemoryStore::new([])], &[]).unwrap();
    let job = R::register(&mut p, Task::read(&[]), 0).unwrap();
    assert!(matches!(
        R::acquire(r.worker(1).unwrap(), job).await,
        Err(Error::WrongWorker)
    ));
    let job = R::register(&mut p, Task::read(&[]), 0).unwrap();
    let ready = R::acquire(r.worker(0).unwrap(), job).await.unwrap();
    assert!(matches!(
        R::commit(r.worker(1).unwrap(), ready.execute().unwrap()),
        Err(Error::WrongWorker)
    ));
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
async fn undeclared_writes_are_rejected_before_any_write_is_applied() {
    let observed = ObservedStore(Arc::new(MemoryStore::new([(1, 10)])));
    let (runtime, mut planner) = Local::new(observed.clone(), &[1]).unwrap();
    let job = Local::<ObservedStore>::register(&mut planner, BadWrite, 0).unwrap();
    let handle = runtime.dispatch(job).unwrap();
    assert!(matches!(
        <Local<ObservedStore> as DeterRt<BadWrite>>::join(&runtime, handle).await,
        Err(Error::UndeclaredAccess(2))
    ));
    assert_eq!(observed.read(1), Some(10));
    assert_eq!(observed.read(2), None);
}

#[tokio::test]
async fn transfer_removes_source_state_and_overwrites_a_stale_destination_copy() {
    let a = ObservedStore(Arc::new(MemoryStore::new([(1, 10)])));
    let b = ObservedStore(Arc::new(MemoryStore::new([(1, -1)])));
    let (runtime, mut planner) = Remote::new(vec![a.clone(), b.clone()], &[(1, 0)]).unwrap();
    let job = Remote::<ObservedStore>::register(&mut planner, Task::read(&[1]), 1).unwrap();
    let handle = runtime.dispatch(job).unwrap();
    let completion = timeout(
        Duration::from_secs(1),
        <Remote<ObservedStore> as DeterRt<Task>>::join(&runtime, handle),
    )
    .await
    .unwrap()
    .unwrap();
    assert_eq!(completion.output, 10);
    assert_eq!(a.read(1), None);
    assert_eq!(b.read(1), Some(10));
}

struct ConcurrentStore {
    values: MemoryStore<i64>,
    entering: std::sync::Mutex<usize>,
    both_entered: std::sync::Condvar,
}

impl CommitStore for ConcurrentStore {
    type Value = i64;
    fn read(&self, object: ObjId) -> Option<i64> {
        self.values.read(object)
    }
    fn apply(&self, id: InvocationId, writes: &[(ObjId, i64)]) {
        let mut entering = self.entering.lock().unwrap();
        *entering += 1;
        self.both_entered.notify_all();
        let (entering, timeout) = self
            .both_entered
            .wait_timeout_while(entering, Duration::from_secs(3), |entered| *entered < 2)
            .unwrap();
        assert!(!timeout.timed_out(), "runtime serialized disjoint commits");
        drop(entering);
        self.values.apply(id, writes);
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn disjoint_tasks_can_commit_concurrently_on_one_worker() {
    type Rt = Local<ConcurrentStore>;
    let (runtime, mut p) = Rt::new(
        ConcurrentStore {
            values: MemoryStore::new([(1, 10), (2, 20)]),
            entering: std::sync::Mutex::new(0),
            both_entered: std::sync::Condvar::new(),
        },
        &[1, 2],
    )
    .unwrap();
    let a = Rt::register(&mut p, Task::write(&[1], 1), 0).unwrap();
    let b = Rt::register(&mut p, Task::write(&[2], 1), 0).unwrap();
    let a = runtime.dispatch(a).unwrap();
    let b = runtime.dispatch(b).unwrap();
    assert_eq!(runtime.join(a).await.unwrap().output, 10);
    assert_eq!(runtime.join(b).await.unwrap().output, 20);
}
