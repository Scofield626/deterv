use super::*;
use deterv_move::Resources;
use move_core_types::value::MoveValue;
use workload::{address, counter_tag, transaction};

#[test]
fn generated_workloads_match_move_sequential_execution_and_counter_oracle() {
    let modules = workload::compile().unwrap();
    for workload in [
        Workload::Disjoint,
        Workload::Uniform,
        Workload::Skewed,
        Workload::Counter,
    ] {
        let generated = workload::generate(workload, 128, 128, 5, 42).unwrap();
        let store = MoveStore::new(generated.initial.clone());
        let expected = execute_sequential(
            &store,
            &mut MoveExecutor::new(&store, modules.clone()),
            &generated.tasks,
        )
        .unwrap();
        assert!(expected
            .iter()
            .all(|output| output.status == VMStatus::Executed));
        assert_eq!(store.snapshot(), generated.expected);
        for workers in [1, 2, 4] {
            let store = MoveStore::new(generated.initial.clone());
            let mut runtime =
                BlockStmRuntime::new(store.clone(), NonZeroUsize::new(workers).unwrap(), || {
                    MoveExecutor::new(&store, modules.clone())
                });
            let output = runtime.run_block(generated.tasks.clone()).unwrap();
            assert_eq!(output.results, expected);
            assert_eq!(runtime.store().snapshot(), generated.expected);
        }
    }
}

#[test]
fn resource_creation_deletion_and_abort_are_isolated_across_attempts_and_blocks() {
    let modules = workload::compile().unwrap();
    let account = address(7);
    let increment = transaction(
        "increment",
        vec![MoveValue::Address(account), MoveValue::U64(2)],
    );
    let mut malformed = increment.clone();
    malformed.args[0].clear();
    let tasks: Vec<_> = [
        transaction(
            "create",
            vec![MoveValue::Signer(account), MoveValue::U64(5)],
        ),
        increment.clone(),
        transaction("abort_after_write", vec![MoveValue::Address(account)]),
        transaction("remove", vec![MoveValue::Address(account)]),
        increment.clone(), // A deleted resource is absent, including during speculative reads.
        transaction(
            "create",
            vec![MoveValue::Signer(account), MoveValue::U64(11)],
        ),
        malformed,
        increment.clone(),
    ]
    .into_iter()
    .enumerate()
    .map(|(i, txn)| (i as u64, txn))
    .collect();
    let store = MoveStore::default();
    let expected = execute_sequential(
        &store,
        &mut MoveExecutor::new(&store, modules.clone()),
        &tasks,
    )
    .unwrap();
    for (i, output) in expected.iter().enumerate() {
        if [2, 4, 6].contains(&i) {
            assert_ne!(output.status, VMStatus::Executed);
            assert!(output.effects.accounts().is_empty());
        } else {
            assert_eq!(output.status, VMStatus::Executed);
        }
    }
    let expected_state = Resources::from([(
        (account, counter_tag()),
        14_u64.to_le_bytes().to_vec().into(),
    )]);
    assert_eq!(store.snapshot(), expected_state);
    for workers in [1, 2, 4] {
        let store = MoveStore::default();
        let mut runtime =
            BlockStmRuntime::new(store.clone(), NonZeroUsize::new(workers).unwrap(), || {
                MoveExecutor::new(&store, modules.clone())
            });
        assert_eq!(runtime.run_block(tasks.clone()).unwrap().results, expected);
        assert_eq!(store.snapshot(), expected_state);
        let next = runtime.run_block(vec![(0, increment.clone())]).unwrap();
        assert_eq!(next.results[0].status, VMStatus::Executed);
        assert_eq!(
            store.snapshot()[&(account, counter_tag())].as_ref(),
            &17_u64.to_le_bytes()
        );
    }
}
