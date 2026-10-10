//! A small generated Move workload, checked against sequential execution.
use std::num::NonZeroUsize;
use std::time::Instant;

use anyhow::{bail, ensure, Result};
use clap::Parser;
use deterv::unverified_rt::block_stm::{execute_sequential, BlockStmRuntime};
use deterv_move::{MoveExecutor, MoveStore, MoveTransaction};
use legacy_move_compiler::compiled_unit::AnnotatedCompiledUnit;
use move_core_types::{
    account_address::AccountAddress,
    identifier::Identifier,
    language_storage::ModuleId,
    value::{serialize_values, MoveValue},
    vm_status::VMStatus,
};
use move_vm_test_utils::InMemoryStorage;

#[derive(Parser)]
struct Config {
    #[arg(long, default_value = "4")]
    workers: NonZeroUsize,
    #[arg(long, default_value = "1000")]
    tasks: NonZeroUsize,
    #[arg(long, default_value = "100")]
    objects: NonZeroUsize,
}

fn compile() -> Result<InMemoryStorage> {
    let (_, units) = move_compiler_v2::run_move_compiler_to_stderr(move_compiler_v2::Options {
        sources: vec![concat!(env!("CARGO_MANIFEST_DIR"), "/bench.move").to_owned()],
        ..Default::default()
    })?;
    let mut modules = InMemoryStorage::new();
    for unit in units {
        let AnnotatedCompiledUnit::Module(unit) = unit else {
            bail!("expected a Move module")
        };
        let module = unit.named_module.module;
        let mut bytes = Vec::new();
        module.serialize(&mut bytes)?;
        modules.add_module_bytes(module.self_addr(), module.self_name(), bytes.into());
    }
    Ok(modules)
}

fn address(index: usize) -> AccountAddress {
    let mut bytes = [0; AccountAddress::LENGTH];
    bytes[AccountAddress::LENGTH - 8..].copy_from_slice(&(index as u64).to_be_bytes());
    AccountAddress::new(bytes)
}

fn transaction(function: &str, args: Vec<MoveValue>) -> MoveTransaction {
    MoveTransaction {
        module: ModuleId::new(address(0x42), Identifier::new("bench").unwrap()),
        function: Identifier::new(function).unwrap(),
        type_args: vec![],
        args: serialize_values(&args),
    }
}

fn main() -> Result<()> {
    let config = Config::parse();
    let modules = compile()?;
    // Create resources in Move, then distribute increments across their addresses.
    let creates = (0..config.objects.get()).map(|i| {
        transaction(
            "create",
            vec![MoveValue::Signer(address(i)), MoveValue::U64(0)],
        )
    });
    let increments = (0..config.tasks.get()).map(|i| {
        transaction(
            "increment",
            vec![MoveValue::Address(address(i % config.objects.get()))],
        )
    });
    let tasks: Vec<_> = creates
        .chain(increments)
        .enumerate()
        .map(|(i, txn)| (i as u64, txn))
        .collect();

    let reference = MoveStore::default();
    let expected = execute_sequential(
        &reference,
        &mut MoveExecutor::new(&reference, modules.clone()),
        &tasks,
    )
    .map_err(|error| anyhow::anyhow!("{error}"))?;
    let store = MoveStore::default();
    let mut runtime = BlockStmRuntime::new(store.clone(), config.workers, || {
        MoveExecutor::new(&store, modules.clone())
    });
    let start = Instant::now();
    let output = runtime
        .run_block(tasks)
        .map_err(|error| anyhow::anyhow!("{error}"))?;
    let elapsed = start.elapsed();
    ensure!(
        output
            .results
            .iter()
            .all(|result| result.status == VMStatus::Executed),
        "Move transaction failed"
    );
    ensure!(
        output.results == expected && store.snapshot() == reference.snapshot(),
        "Move results differ from sequential execution"
    );
    println!("transactions,workers,elapsed_ns,store_apply_ns,executions,aborts");
    println!(
        "{},{},{},{},{},{}",
        output.results.len(),
        config.workers,
        elapsed.as_nanos(),
        output.store_apply_time.as_nanos(),
        output.stats.executions,
        output.stats.aborts
    );
    Ok(())
}

#[test]
fn move_resources_commit_and_abort_without_leaking_writes() {
    let modules = compile().unwrap();
    let account = address(7);
    let call = |name| transaction(name, vec![MoveValue::Address(account)]);
    let create = || {
        transaction(
            "create",
            vec![MoveValue::Signer(account), MoveValue::U64(5)],
        )
    };
    let txns = [
        create(),
        call("increment"),
        call("abort_after_write"),
        call("increment"),
        call("remove"),
        call("increment"),
        create(),
        call("increment"),
    ];
    let tasks: Vec<_> = txns
        .into_iter()
        .enumerate()
        .map(|(i, txn)| (i as u64, txn))
        .collect();
    for workers in [1, 4] {
        let store = MoveStore::default();
        let mut runtime =
            BlockStmRuntime::new(store.clone(), NonZeroUsize::new(workers).unwrap(), || {
                MoveExecutor::new(&store, modules.clone())
            });
        let output = runtime.run_block(tasks.clone()).unwrap();
        for (i, result) in output.results.iter().enumerate() {
            assert_eq!(result.status == VMStatus::Executed, ![2, 5].contains(&i));
            if [2, 5].contains(&i) {
                assert!(result.effects.accounts().is_empty());
            }
        }
        // The abort must leave 6 intact, so the next increment writes 7.
        let effect = output.results[3]
            .effects
            .resources()
            .next()
            .unwrap()
            .2
            .ok()
            .unwrap();
        assert_eq!(effect.as_ref(), &7_u64.to_le_bytes());
        runtime.run_block(vec![(0, call("increment"))]).unwrap();
        let state = store.snapshot();
        assert_eq!(state.len(), 1);
        assert_eq!(
            state.values().next().unwrap().as_ref(),
            &7_u64.to_le_bytes()
        );
    }
}
