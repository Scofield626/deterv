//! Synthetic Block-STM measurements; generation, reset, and checking are not timed.
use std::collections::HashMap;
use std::num::NonZeroUsize;
use std::time::Instant;

use deterv::unverified_rt::block_stm::{
    execute_sequential, AttemptResult, BlockStmExecutor, BlockStmReadView, BlockStmRuntime,
    BlockStmStats, ReadError,
};
use deterv::unverified_rt::{CommitStore, ObjId, TaskID};

#[derive(Default)]
struct Store(dashmap::DashMap<ObjId, u64>);

impl Store {
    fn reset(&self, initial: &HashMap<ObjId, u64>) {
        self.0.clear();
        for (&key, &value) in initial {
            self.0.insert(key, value);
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
    fn store_read(&self, key: &ObjId) -> Option<u64> {
        self.0.get(key).map(|entry| *entry)
    }
    fn store_apply(&self, _: TaskID, writes: &[(ObjId, u64)]) {
        for &(key, value) in writes {
            self.0.insert(key, value);
        }
    }
}

#[derive(Clone, Copy)]
enum Transaction {
    Transfer { from: ObjId, to: ObjId },
    Increment { key: ObjId },
    Dynamic { key: ObjId, objects: u64 },
    Read { key: ObjId },
}

impl Transaction {
    fn execute(
        &self,
        mut get: impl FnMut(ObjId) -> Result<Option<u64>, ReadError>,
        iterations: usize,
    ) -> AttemptResult<u64, u64, std::convert::Infallible> {
        let (mut receipt, writes) = match *self {
            Self::Transfer { from, to } => {
                let source = get(from)?.unwrap_or(0);
                let destination = get(to)?.unwrap_or(0);
                let amount = source.min(1);
                let writes = vec![(from, source - amount), (to, destination + amount)];
                (source ^ destination.rotate_left(13), writes)
            }
            Self::Increment { key } => {
                let value = get(key)?.unwrap_or(0) + 1;
                (value, vec![(key, value)])
            }
            Self::Dynamic { key, objects } => {
                let target = ObjId {
                    id: get(key)?.unwrap_or(0) % objects,
                };
                let value = get(target)?.unwrap_or(0) + 1;
                (value, vec![(target, value)])
            }
            Self::Read { key } => (get(key)?.unwrap_or(0), vec![]),
        };
        for _ in 0..iterations {
            receipt =
                std::hint::black_box(receipt.wrapping_mul(6364136223846793005).wrapping_add(1));
        }
        Ok((receipt, writes))
    }
}

struct SyntheticExecutor {
    iterations: usize,
}

impl BlockStmExecutor<Store> for SyntheticExecutor {
    type Transaction = Transaction;
    type Output = u64;
    type Error = std::convert::Infallible;
    fn execute(
        &mut self,
        tx: &Transaction,
        view: &mut BlockStmReadView<'_, Store>,
    ) -> AttemptResult<u64, u64, Self::Error> {
        tx.execute(|key| view.get(key), self.iterations)
    }
}

struct Config {
    workload: String,
    workers: NonZeroUsize,
    tasks: usize,
    objects: u64,
    hot_percent: u64,
    seed: u64,
    rounds: usize,
    iterations: usize,
}

impl Config {
    fn parse(args: &[String]) -> Result<Self, String> {
        let mut config = Self {
            workload: "uniform".into(),
            workers: NonZeroUsize::new(4).unwrap(),
            tasks: 1000,
            objects: 2048,
            hot_percent: 90,
            seed: 1,
            rounds: 5,
            iterations: 1000,
        };
        for pair in args.chunks(2) {
            if pair.len() != 2 {
                return Err(format!("missing value for {}", pair[0]));
            }
            let value = &pair[1];
            let number = || {
                value
                    .parse::<u64>()
                    .map_err(|_| format!("invalid integer: {value}"))
            };
            let size =
                || usize::try_from(number()?).map_err(|_| format!("integer too large: {value}"));
            match pair[0].as_str() {
                "--workload" => config.workload = value.clone(),
                "--workers" => {
                    config.workers = NonZeroUsize::new(size()?).ok_or("workers must be positive")?
                }
                "--tasks" => config.tasks = size()?,
                "--objects" => config.objects = number()?,
                "--hot-percent" => config.hot_percent = number()?,
                "--seed" => config.seed = number()?,
                "--rounds" => config.rounds = size()?,
                "--iterations" => config.iterations = size()?,
                flag => return Err(format!("unknown option: {flag}")),
            }
        }
        if config.tasks == 0 || config.objects < 2 || config.rounds == 0 || config.hot_percent > 100
        {
            return Err(
                "tasks and rounds must be positive; objects >= 2; hot-percent <= 100".into(),
            );
        }
        match config.workload.as_str() {
            "disjoint" if (config.tasks as u64) > config.objects / 2 => {
                return Err("disjoint needs at least two objects per task".into())
            }
            "disjoint" | "uniform" | "skewed" | "counter" | "dynamic" | "readers" => {}
            _ => return Err("unknown workload; use --help".into()),
        }
        Ok(config)
    }

    fn generate(&self) -> Vec<Transaction> {
        let mut random = self.seed;
        let mut next = || {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
            random >> 16
        };
        (0..self.tasks)
            .map(|index| {
                let mut from = next() % self.objects;
                if self.workload == "skewed" && next() % 100 < self.hot_percent {
                    from = 0;
                }
                let to = (from + 1 + next() % (self.objects - 1)) % self.objects;
                let key = ObjId { id: from };
                match self.workload.as_str() {
                    "counter" => Transaction::Increment {
                        key: ObjId { id: 0 },
                    },
                    "dynamic" => Transaction::Dynamic {
                        key,
                        objects: self.objects,
                    },
                    "readers" => Transaction::Read { key },
                    "disjoint" => Transaction::Transfer {
                        from: ObjId {
                            id: 2 * index as u64,
                        },
                        to: ObjId {
                            id: 2 * index as u64 + 1,
                        },
                    },
                    _ => Transaction::Transfer {
                        from: key,
                        to: ObjId { id: to },
                    },
                }
            })
            .collect()
    }
}

fn block(transactions: &[Transaction]) -> Vec<(TaskID, Transaction)> {
    transactions
        .iter()
        .copied()
        .enumerate()
        .map(|(index, transaction)| (index as u64, transaction))
        .collect()
}

fn measure(config: Config) {
    let transactions = config.generate();
    let initial: HashMap<_, _> = (0..config.objects)
        .map(|id| (ObjId { id }, 1_000_000 + id))
        .collect();
    // The map reference bypasses both runners and CommitStore, as in the epoch example.
    let mut expected_store = initial.clone();
    let expected: Vec<_> = transactions
        .iter()
        .map(|tx| {
            let (output, writes) = tx
                .execute(
                    |key| Ok(expected_store.get(&key).copied()),
                    config.iterations,
                )
                .unwrap();
            expected_store.extend(writes);
            output
        })
        .collect();
    let sequential_store = Store::default();
    let mut sequential_executor = SyntheticExecutor {
        iterations: config.iterations,
    };
    let mut runtime =
        BlockStmRuntime::new(Store::default(), config.workers, || SyntheticExecutor {
            iterations: config.iterations,
        });
    println!("mode,workload,workers,tasks,objects,hot_percent,seed,iterations,round,elapsed_ns,accepted_per_second,executions,validations,aborts,dependency_waits,store_apply_ns");
    // Exclude round zero; alternate which runner executes first in each round.
    for round in 0..=config.rounds {
        for offset in 0..2 {
            let parallel = (round + offset) % 2 == 1;
            let tasks = block(&transactions);
            let store = if parallel {
                runtime.store()
            } else {
                &sequential_store
            };
            store.reset(&initial);
            let start = Instant::now();
            let (results, stats, store_apply_time) = if parallel {
                let output = runtime.run_block(tasks).unwrap();
                (output.results, output.stats, Some(output.store_apply_time))
            } else {
                let results =
                    execute_sequential(&sequential_store, &mut sequential_executor, &tasks)
                        .unwrap();
                (
                    results,
                    BlockStmStats {
                        executions: config.tasks,
                        ..BlockStmStats::default()
                    },
                    None,
                )
            };
            let elapsed = start.elapsed();
            let store = if parallel {
                runtime.store()
            } else {
                &sequential_store
            };
            assert_eq!(results, expected, "accepted output mismatch");
            assert_eq!(store.snapshot(), expected_store, "final state mismatch");
            if round > 0 {
                println!(
                    "{},{},{},{},{},{},{},{},{},{},{:.3},{},{},{},{},{}",
                    if parallel { "block-stm" } else { "sequential" },
                    config.workload,
                    if parallel { config.workers.get() } else { 1 },
                    config.tasks,
                    config.objects,
                    config.hot_percent,
                    config.seed,
                    config.iterations,
                    round,
                    elapsed.as_nanos(),
                    config.tasks as f64 / elapsed.as_secs_f64(),
                    stats.executions,
                    stats.validations,
                    stats.aborts,
                    stats.dependency_waits,
                    store_apply_time
                        .map(|time| time.as_nanos().to_string())
                        .unwrap_or_default()
                );
            }
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.iter().any(|arg| arg == "--help") {
        println!("block_stm [--workload disjoint|uniform|skewed|counter|dynamic|readers] [--workers 4] [--tasks 1000] [--objects 2048] [--hot-percent 90] [--seed 1] [--rounds 5] [--iterations 1000]");
        return;
    }
    match Config::parse(&args) {
        Ok(config) => measure(config),
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn invalid_dimensions_and_options_are_rejected() {
        for args in [
            vec!["--workers", "0"],
            vec!["--tasks", "0"],
            vec!["--objects", "1"],
            vec!["--rounds", "0"],
            vec!["--hot-percent", "101"],
            vec!["--unknown", "1"],
            vec!["--workload", "missing"],
            vec!["--seed"],
            vec!["--tasks", "bad"],
            vec!["--workload", "disjoint", "--objects", "2"],
        ] {
            let args: Vec<_> = args.into_iter().map(str::to_owned).collect();
            assert!(Config::parse(&args).is_err(), "{args:?}");
        }
    }
}
