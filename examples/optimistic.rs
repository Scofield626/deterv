//! Compare a fixed CPU workload across sequential and unverified runtimes.
use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;

use deterv::unverified_rt::optimistic::{OptimisticRuntime, ReadView};
use deterv::unverified_rt::{
    spawn_task, CommitStore, ObjId, SeqNum, VersionedDependencyController, INITIAL_VERSION,
};

#[derive(Default)]
struct Store(dashmap::DashMap<ObjId, u64>);

impl Store {
    fn snapshot(&self) -> HashMap<ObjId, u64> {
        self.0
            .iter()
            .map(|entry| (*entry.key(), *entry.value()))
            .collect()
    }
}

impl CommitStore for Store {
    type Value = u64;

    fn store_read(&self, object: &ObjId) -> Option<u64> {
        self.0.get(object).map(|value| *value)
    }

    fn store_apply(&self, _task_id: u64, writes: &[(ObjId, u64)]) {
        for &(object, value) in writes {
            self.0.insert(object, value);
        }
    }
}

#[derive(Clone, Copy)]
struct Task {
    object: ObjId,
    writes: bool,
    iterations: usize,
}

impl Task {
    fn execute(&self, get: impl FnOnce(ObjId) -> Option<u64>) -> (u64, Vec<(ObjId, u64)>) {
        let mut value = get(self.object).unwrap_or(7);
        for _ in 0..self.iterations {
            value = std::hint::black_box(value.wrapping_mul(6364136223846793005).wrapping_add(1));
        }
        let writes = if self.writes {
            vec![(self.object, value)]
        } else {
            vec![]
        };
        (value, writes)
    }
}

async fn pessimistic(tasks: &[Task]) -> (Vec<u64>, HashMap<ObjId, u64>) {
    let controller = Arc::new(VersionedDependencyController::new());
    let store = Arc::new(Store::default());
    let mut versions = HashMap::new();
    let mut handles = Vec::with_capacity(tasks.len());
    for &task in tasks {
        let version = versions.entry(task.object).or_insert(INITIAL_VERSION);
        let store = store.clone();
        let task_id = controller.next_task_id();
        handles.push(spawn_task(
            controller.clone(),
            vec![(task.object, SeqNum::new(*version))],
            task_id,
            move || async move {
                tokio::task::spawn_blocking(move || {
                    let (result, writes) = task.execute(|key| store.store_read(&key));
                    store.store_apply(task_id, &writes);
                    result
                })
                .await
                .unwrap()
            },
        ));
        *version += 1;
    }
    let mut results = Vec::with_capacity(handles.len());
    for handle in handles {
        results.push(handle.await.unwrap());
    }
    let values = store.snapshot();
    (results, values)
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.iter().any(|arg| arg == "--help") {
        println!(
            "optimistic [readers|disjoint|contended] [workers=4] [tasks=1000] [iterations=100000]"
        );
        return;
    }
    assert!(args.len() <= 4, "use --help for arguments");
    let workload = args.first().map(String::as_str).unwrap_or("readers");
    let number = |index: usize, default: usize| {
        args.get(index)
            .map(|s| s.parse::<usize>().expect("expected an integer"))
            .unwrap_or(default)
    };
    let workers = number(1, 4);
    let count = number(2, 1000);
    let iterations = number(3, 100_000);
    assert!(workers > 0, "workers must be positive");
    assert!(matches!(workload, "readers" | "disjoint" | "contended"));
    let tasks: Vec<_> = (0..count)
        .map(|index| Task {
            object: ObjId::new(match workload {
                "readers" => 0,
                "disjoint" => index as u64,
                _ => (index % 8) as u64,
            }),
            writes: workload != "readers",
            iterations,
        })
        .collect();
    let executor = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .max_blocking_threads(workers)
        .build()
        .unwrap();
    println!("workload={workload} workers={workers} tasks={count} iterations={iterations}");
    let mut expected_store = HashMap::new();
    let start = Instant::now();
    let expected: Vec<_> = tasks
        .iter()
        .map(|task| {
            let (result, writes) = task.execute(|key| expected_store.get(&key).copied());
            expected_store.extend(writes);
            result
        })
        .collect();
    let sequential = start.elapsed();
    let mut runtime = OptimisticRuntime::new(Store::default(), workers.try_into().unwrap());
    let callbacks = tasks
        .iter()
        .copied()
        .map(|task| move |view: &mut ReadView<'_, Store>| task.execute(|key| view.get(key)))
        .collect();
    let start = Instant::now();
    let output = executor.block_on(runtime.run_epoch(callbacks)).unwrap();
    let optimistic = start.elapsed();
    assert_eq!(output.results, expected);
    assert_eq!(runtime.store().snapshot(), expected_store);
    let start = Instant::now();
    let (results, values) = executor.block_on(pessimistic(&tasks));
    let pessimistic = start.elapsed();
    assert_eq!(results, expected);
    assert_eq!(values, expected_store);
    println!("sequential={sequential:?} optimistic={optimistic:?} pessimistic={pessimistic:?}");
    println!(
        "speedup={:.2} retries={} timings={:?}",
        sequential.as_secs_f64() / optimistic.as_secs_f64(),
        output.retries,
        output.timings
    );
    // Linux process high-water mark includes all three runs and the reference data.
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        if let Some(peak) = status.lines().find(|line| line.starts_with("VmHWM:")) {
            println!("process_peak_memory: {peak}");
        }
    }
}
