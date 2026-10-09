use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Mutex;

use deterv::unverified_rt::block_stm::{
    execute_sequential, executor_fn, AttemptError, AttemptResult, BlockError, ReadView, Task,
    TransactionExecutor,
};
use deterv::unverified_rt::{CommitStore, ObjId, TaskID};

const KEY: ObjId = ObjId { id: 1 };
type Batch<V> = (TaskID, Vec<(ObjId, V)>);

struct Store<V> {
    values: Mutex<HashMap<ObjId, V>>,
    batches: Mutex<Vec<Batch<V>>>,
}

impl<V> Store<V> {
    fn new(value: V) -> Self {
        Self {
            values: Mutex::new(HashMap::from([(KEY, value)])),
            batches: Mutex::new(Vec::new()),
        }
    }
}

impl<V: Clone + Send> CommitStore for Store<V> {
    type Value = V;

    fn store_read(&self, object: &ObjId) -> Option<V> {
        self.values.lock().unwrap().get(object).cloned()
    }

    fn store_apply(&self, task_id: TaskID, writes: &[(ObjId, V)]) {
        self.batches
            .lock()
            .unwrap()
            .push((task_id, writes.to_vec()));
        self.values.lock().unwrap().extend(writes.iter().cloned());
    }
}

#[test]
fn closure_reads_predecessor_writes_and_preserves_batches() {
    let store = Store::new(1_u64);
    let mut executor = executor_fn(
        |increment: &u64, view: &mut ReadView<'_, Store<u64>>| -> AttemptResult<_, _, String> {
            assert!(store.batches.lock().unwrap().is_empty());
            assert_eq!(view.get(ObjId { id: 99 })?, None);
            let value = view.get(KEY)?.unwrap() + increment;
            let writes = if *increment == 0 {
                vec![]
            } else {
                vec![(KEY, 100), (KEY, value)]
            };
            Ok((value, writes))
        },
    );
    let tasks = [
        Task {
            id: 20,
            transaction: 5,
        },
        Task {
            id: 1,
            transaction: 2,
        },
        Task {
            id: 7,
            transaction: 0,
        },
    ];
    assert_eq!(
        execute_sequential(&store, &mut executor, &tasks).unwrap(),
        [6, 8, 8]
    );
    assert_eq!(store.store_read(&KEY), Some(8));
    assert_eq!(
        *store.batches.lock().unwrap(),
        [
            (20, vec![(KEY, 100), (KEY, 6)]),
            (1, vec![(KEY, 100), (KEY, 8)]),
            (7, vec![])
        ]
    );
}

#[derive(Debug)]
enum FakeTransaction {
    Delete,
    Read,
    Reject,
}

#[derive(Debug, PartialEq)]
enum Receipt {
    Deleted,
    Value(Option<Vec<u8>>),
    Rejected,
}

// A sequential executor does not need Send or Sync, including for its local caches.
struct FakeVm {
    name: Rc<str>,
    attempts: usize,
}

impl TransactionExecutor<Store<Option<Vec<u8>>>> for FakeVm {
    type Transaction = FakeTransaction;
    type Output = Receipt;
    type Error = String;

    fn execute(
        &mut self,
        transaction: &FakeTransaction,
        view: &mut ReadView<'_, Store<Option<Vec<u8>>>>,
    ) -> AttemptResult<Option<Vec<u8>>, Receipt, String> {
        assert_eq!(&*self.name, "fake");
        self.attempts += 1;
        Ok(match transaction {
            FakeTransaction::Delete => (Receipt::Deleted, vec![(KEY, None)]),
            FakeTransaction::Read => (Receipt::Value(view.get(KEY)?.flatten()), vec![]),
            FakeTransaction::Reject => (Receipt::Rejected, vec![]),
        })
    }
}

#[test]
fn typed_executor_preserves_tombstones_and_application_rejections() {
    let store = Store::new(Some(vec![1, 2, 3]));
    let mut vm = FakeVm {
        name: Rc::from("fake"),
        attempts: 0,
    };
    let tasks = [
        Task {
            id: 8,
            transaction: FakeTransaction::Delete,
        },
        Task {
            id: 3,
            transaction: FakeTransaction::Read,
        },
        Task {
            id: 5,
            transaction: FakeTransaction::Reject,
        },
    ];
    let outputs = execute_sequential(&store, &mut vm, &tasks).unwrap();
    assert_eq!(
        outputs,
        [Receipt::Deleted, Receipt::Value(None), Receipt::Rejected]
    );
    assert_eq!(vm.attempts, 3);
    assert_eq!(store.store_read(&KEY), Some(None));
    assert_eq!(store.batches.lock().unwrap().len(), 3);
}

#[test]
fn fatal_executor_error_discards_all_buffered_writes() {
    let store = Store::new(10_u64);
    let mut executor = executor_fn(
        |fail: &bool, view: &mut ReadView<'_, Store<u64>>| -> AttemptResult<_, (), &str> {
            let value = view.get(KEY)?.unwrap();
            if *fail {
                assert_eq!(value, 11);
                Err(AttemptError::Failed("invalid input"))
            } else {
                Ok(((), vec![(KEY, value + 1)]))
            }
        },
    );
    let tasks = [
        Task {
            id: 9,
            transaction: false,
        },
        Task {
            id: 4,
            transaction: true,
        },
    ];
    assert!(matches!(
        execute_sequential(&store, &mut executor, &tasks),
        Err(BlockError::Execution {
            task_id: 4,
            error: AttemptError::Failed("invalid input")
        })
    ));
    assert_eq!(store.store_read(&KEY), Some(10));
    assert!(store.batches.lock().unwrap().is_empty());
}

#[test]
fn empty_and_duplicate_id_blocks_do_not_invoke_the_executor() {
    let store = Store::new(10_u64);
    let mut executor = executor_fn(
        |_: &(), _: &mut ReadView<'_, Store<u64>>| -> AttemptResult<_, (), String> {
            panic!("no task should execute")
        },
    );
    assert!(execute_sequential(&store, &mut executor, &[])
        .unwrap()
        .is_empty());
    let tasks = [
        Task {
            id: 2,
            transaction: (),
        },
        Task {
            id: 2,
            transaction: (),
        },
    ];
    assert!(matches!(
        execute_sequential(&store, &mut executor, &tasks),
        Err(BlockError::DuplicateTaskId(2))
    ));
    assert!(store.batches.lock().unwrap().is_empty());
}
