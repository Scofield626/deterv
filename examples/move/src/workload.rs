use std::collections::BTreeMap;

use anyhow::{bail, ensure, Result};
use clap::ValueEnum;
use deterv::unverified_rt::TaskID;
use deterv_move::{Modules, MoveTransaction, Resources};
use legacy_move_compiler::compiled_unit::AnnotatedCompiledUnit;
use move_core_types::{
    account_address::AccountAddress,
    identifier::Identifier,
    language_storage::{ModuleId, StructTag},
    value::{serialize_values, MoveValue},
};

#[derive(Clone, Copy, Debug, ValueEnum)]
pub enum Workload {
    Disjoint,
    Uniform,
    Skewed,
    Counter,
}

pub fn compile() -> Result<Modules> {
    let (_, units) = move_compiler_v2::run_move_compiler_to_stderr(move_compiler_v2::Options {
        sources: vec![concat!(env!("CARGO_MANIFEST_DIR"), "/bench.move").to_owned()],
        ..Default::default()
    })?;
    let mut modules = BTreeMap::new();
    for unit in units {
        let AnnotatedCompiledUnit::Module(unit) = unit else {
            bail!("expected a Move module")
        };
        let module = unit.named_module.module;
        let mut bytes = Vec::new();
        module.serialize(&mut bytes)?;
        modules.insert(module.self_id(), bytes.into());
    }
    Ok(Modules::new(modules))
}

pub fn address(index: u64) -> AccountAddress {
    let mut bytes = [0; AccountAddress::LENGTH];
    bytes[AccountAddress::LENGTH - 8..].copy_from_slice(&index.to_be_bytes());
    AccountAddress::new(bytes)
}

pub fn counter_tag() -> StructTag {
    StructTag {
        address: address(0x42),
        module: Identifier::new("bench").unwrap(),
        name: Identifier::new("Counter").unwrap(),
        type_args: vec![],
    }
}

pub fn transaction(function: &str, args: Vec<MoveValue>) -> MoveTransaction {
    MoveTransaction {
        module: ModuleId::new(address(0x42), Identifier::new("bench").unwrap()),
        function: Identifier::new(function).unwrap(),
        type_args: vec![],
        args: serialize_values(&args),
    }
}

pub struct Generated {
    pub tasks: Vec<(TaskID, MoveTransaction)>,
    pub initial: Resources,
    pub expected: Resources,
}

pub fn generate(
    workload: Workload,
    tasks: usize,
    objects: u64,
    iterations: u64,
    seed: u64,
) -> Result<Generated> {
    ensure!(
        tasks > 0 && objects > 0,
        "tasks and objects must be positive"
    );
    ensure!(
        !matches!(workload, Workload::Disjoint) || objects >= tasks as u64,
        "disjoint requires at least one object per transaction"
    );
    let delta = iterations
        .checked_add(1)
        .ok_or_else(|| anyhow::anyhow!("iterations overflow"))?;
    let mut random = seed;
    let mut counts = BTreeMap::<u64, u64>::new();
    let tasks = (0..tasks)
        .map(|i| {
            random = random
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            // Use upper bits; the low bits of an LCG have short periods.
            let sample = random >> 16;
            let key = match workload {
                Workload::Disjoint => i as u64,
                Workload::Uniform => sample % objects,
                Workload::Skewed => {
                    if sample % 10 < 9 {
                        0
                    } else {
                        (sample / 10) % objects
                    }
                }
                Workload::Counter => 0,
            };
            let count = counts.entry(key).or_default();
            *count = count
                .checked_add(delta)
                .ok_or_else(|| anyhow::anyhow!("counter overflow"))?;
            Ok((
                i as TaskID,
                transaction(
                    "increment",
                    vec![MoveValue::Address(address(key)), MoveValue::U64(iterations)],
                ),
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    let initial: Resources = (0..objects)
        .map(|key| {
            (
                (address(key), counter_tag()),
                0_u64.to_le_bytes().to_vec().into(),
            )
        })
        .collect();
    let mut expected = initial.clone();
    for (key, count) in counts {
        expected.insert(
            (address(key), counter_tag()),
            count.to_le_bytes().to_vec().into(),
        );
    }
    Ok(Generated {
        tasks,
        initial,
        expected,
    })
}
