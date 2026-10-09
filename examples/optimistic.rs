//! Compare accepted-task throughput across sequential and unverified runtimes.
use std::collections::HashMap;
use std::sync::{Arc, Barrier};
use std::time::Instant;

use deterv::unverified_rt::optimistic::{OptimisticRuntime, ReadView};
use deterv::unverified_rt::{
    spawn_task, CommitStore, ObjId, SeqNum, VersionedDependencyController, INITIAL_VERSION,
};

#[derive(Default)]
struct Store(dashmap::DashMap<ObjId, u64>);

impl Store {
    fn reset(&self, values: &HashMap<ObjId, u64>) {
        self.0.clear();
        for (&object, &value) in values {
            self.0.insert(object, value);
        }
    }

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
        let mut value = get(self.object).expect("workload objects must be initialized");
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

fn sequential(tasks: &[Task], store: &Store) -> Vec<u64> {
    tasks
        .iter()
        .enumerate()
        .map(|(index, task)| {
            let (result, writes) = task.execute(|key| store.store_read(&key));
            store.store_apply(index as u64, &writes);
            result
        })
        .collect()
}

async fn pessimistic(
    tasks: &[Task],
    store: Arc<Store>,
    controller: Arc<VersionedDependencyController>,
) -> Vec<u64> {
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
    results
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    let middle = values.len() / 2;
    if values.len().is_multiple_of(2) {
        (values[middle - 1] + values[middle]) / 2.0
    } else {
        values[middle]
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.iter().any(|arg| arg == "--help") {
        println!(
            "optimistic [readers|disjoint|contended] [workers=4] [tasks=1000] [iterations=100000] [rounds=5]"
        );
        return;
    }
    assert!(args.len() <= 5, "use --help for arguments");
    let workload = args.first().map(String::as_str).unwrap_or("readers");
    let number = |index: usize, default: usize| {
        args.get(index)
            .map(|s| s.parse::<usize>().expect("expected an integer"))
            .unwrap_or(default)
    };
    let workers = number(1, 4);
    let count = number(2, 1000);
    let iterations = number(3, 100_000);
    let rounds = number(4, 5);
    assert!(
        workers > 0 && count > 0 && rounds > 0,
        "workers, tasks, and rounds must be positive"
    );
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
    let initial: HashMap<_, _> = tasks.iter().map(|task| (task.object, 7)).collect();
    // Compute the reference independently of CommitStore and outside all timers.
    let mut expected_store = initial.clone();
    let expected: Vec<_> = tasks
        .iter()
        .map(|task| {
            let (result, writes) = task.execute(|key| expected_store.get(&key).copied());
            expected_store.extend(writes);
            result
        })
        .collect();
    let executor = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .max_blocking_threads(workers)
        .build()
        .unwrap();
    // Start all blocking workers before measuring the pessimistic runtime.
    let gate = Arc::new(Barrier::new(workers));
    let handles: Vec<_> = (0..workers)
        .map(|_| {
            let gate = gate.clone();
            executor.spawn_blocking(move || {
                gate.wait();
            })
        })
        .collect();
    executor.block_on(async {
        for handle in handles {
            handle.await.unwrap();
        }
    });
    let sequential_store = Store::default();
    let pessimistic_store = Arc::new(Store::default());
    let mut optimistic_runtime =
        OptimisticRuntime::new(Store::default(), workers.try_into().unwrap());
    let mut samples: [Vec<f64>; 3] = std::array::from_fn(|_| Vec::with_capacity(rounds));
    println!("workload={workload} workers={workers} tasks={count} iterations={iterations} rounds={rounds}");
    // Round zero warms each implementation. Rotate execution order between rounds.
    for round in 0..=rounds {
        let mut rates = [0.0; 3];
        let mut optimistic_retries = 0;
        for offset in 0..3 {
            let implementation = (round + offset) % 3;
            let (results, elapsed, values, retries) = match implementation {
                0 => {
                    sequential_store.reset(&initial);
                    let start = Instant::now();
                    let results = sequential(&tasks, &sequential_store);
                    let elapsed = start.elapsed();
                    (results, elapsed, sequential_store.snapshot(), 0)
                }
                1 => {
                    optimistic_runtime.store().reset(&initial);
                    let start = Instant::now();
                    let callbacks = tasks
                        .iter()
                        .copied()
                        .map(|task| {
                            move |view: &mut ReadView<'_, Store>| task.execute(|key| view.get(key))
                        })
                        .collect();
                    let output = executor
                        .block_on(optimistic_runtime.run_epoch(callbacks))
                        .unwrap();
                    let elapsed = start.elapsed();
                    (
                        output.results,
                        elapsed,
                        optimistic_runtime.store().snapshot(),
                        output.retries,
                    )
                }
                _ => {
                    pessimistic_store.reset(&initial);
                    let controller = Arc::new(VersionedDependencyController::new());
                    let start = Instant::now();
                    let results = executor.block_on(pessimistic(
                        &tasks,
                        pessimistic_store.clone(),
                        controller.clone(),
                    ));
                    let elapsed = start.elapsed();
                    (results, elapsed, pessimistic_store.snapshot(), 0)
                }
            };
            assert_eq!(
                results, expected,
                "implementation {implementation}, round {round}"
            );
            assert_eq!(
                values, expected_store,
                "implementation {implementation}, round {round}"
            );
            assert!(
                !elapsed.is_zero(),
                "increase the batch size for a measurable duration"
            );
            // Retries consume time but do not count as additional completed tasks.
            rates[implementation] = results.len() as f64 / elapsed.as_secs_f64();
            if implementation == 1 {
                optimistic_retries = retries;
            }
            if round > 0 {
                samples[implementation].push(rates[implementation]);
            }
        }
        if round > 0 {
            println!(
                "round={round} sequential_tps={:.0} optimistic_tps={:.0} pessimistic_tps={:.0} optimistic_retries={optimistic_retries}",
                rates[0], rates[1], rates[2],
            );
        }
    }
    let [sequential, optimistic, pessimistic] = samples.map(median);
    println!(
        "median accepted tasks/s: sequential={sequential:.0} optimistic={optimistic:.0} pessimistic={pessimistic:.0}"
    );
}
