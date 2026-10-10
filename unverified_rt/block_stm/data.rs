// Copyright (c) Aptos Foundation
// Licensed pursuant to the Innovation-Enabling Source Code License, available in third_party/aptos-core/LICENSE.
//! DeterV value/read/output bindings for Aptos's unchanged VersionedData.
//! Publication follows executor.rs::execute; validation uses full-value read versions.
use super::aptos::{
    block_executor::value::SpeculativeValue,
    error::PanicError,
    scheduler::{DependencyResult, DependencyStatus, Scheduler, TWaitForDependency},
    types::{Incarnation, MVDataError, MVDataOutput, TxnIndex, Version},
    versioned_data::VersionedData,
    write_kind::WriteOpKind,
};
use super::{CommitStore, ObjId, ReadError};
use crossbeam_utils::CachePadded;
use parking_lot::Mutex;
use std::collections::{HashMap, HashSet};
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc,
};

// None is initial absence. A workload's deletion marker remains a concrete V.
#[derive(Clone)]
struct StoredValue<V>(Option<Arc<V>>);

impl<V: Clone + PartialEq + Send + Sync> SpeculativeValue for StoredValue<V> {
    fn eq_value(&self, other: &Self) -> bool {
        self.0 == other.0
    }
    fn eq_metadata(&self, _: &Self) -> bool {
        panic!("metadata reads are outside the typed KV adapter")
    }
    fn bytes_len(&self) -> Option<usize> {
        self.0.as_ref().map(|_| 0)
    }
    fn write_op_kind(&self) -> WriteOpKind {
        if self.0.is_some() {
            WriteOpKind::Modification
        } else {
            WriteOpKind::Deletion
        }
    }
}

// Like CapturedReads::get_by_kind, full reads reuse the attempt's captured value.
pub(super) struct BlockStmReads<V>(HashMap<ObjId, (Version, StoredValue<V>)>);
impl<V> BlockStmReads<V> {
    pub fn new() -> Self {
        Self(HashMap::new())
    }
}

type RecordedOutput<V, O> = Option<(O, Vec<(ObjId, V)>)>;
// One instance per batch/epoch, shared by its workers and reused across transaction retries.
// Inputs and outputs have one slot per transaction; into_outputs consumes this instance after execution.
pub(super) struct BlockStmData<V, O> {
    versions: VersionedData<ObjId, StoredValue<V>>,
    // Keep the same per-transaction padded read-set slots as TxnLastInputOutput.
    #[allow(clippy::type_complexity)]
    inputs: Vec<CachePadded<Mutex<Option<Arc<BlockStmReads<V>>>>>>,
    outputs: Vec<CachePadded<Mutex<RecordedOutput<V, O>>>>,
    pub dependency_waits: AtomicUsize,
}

impl<V: Clone + PartialEq + Send + Sync, O> BlockStmData<V, O> {
    pub fn new(count: usize) -> Self {
        Self {
            versions: VersionedData::empty(),
            inputs: (0..count)
                .map(|_| CachePadded::new(Mutex::new(None)))
                .collect(),
            outputs: (0..count)
                .map(|_| CachePadded::new(Mutex::new(None)))
                .collect(),
            dependency_waits: AtomicUsize::new(0),
        }
    }

    pub fn read<S: CommitStore<Value = V>>(
        &self,
        store: &S,
        scheduler: &Scheduler,
        index: TxnIndex,
        reads: &mut BlockStmReads<V>,
        key: ObjId,
    ) -> Result<Option<V>, ReadError> {
        if let Some((_, value)) = reads.0.get(&key) {
            return Ok(value.0.as_deref().cloned());
        }
        loop {
            match self.versions.fetch_data_no_record(&key, index) {
                Ok(MVDataOutput::Versioned(version, value)) => {
                    let result = value.0.as_deref().cloned();
                    reads.0.insert(key, (version, value));
                    return Ok(result);
                }
                Err(MVDataError::Uninitialized) => {
                    self.versions.set_base_value(
                        key,
                        StoredValue(store.store_read(&key).map(Arc::new)),
                        |stored, incoming| {
                            assert!(
                                stored.eq_value(&incoming),
                                "initial store must remain stable"
                            );
                        },
                    );
                }
                Err(MVDataError::Dependency(writer)) => {
                    // An earlier writer aborted, leaving this key's previous write marked as an estimate.
                    // Wait and retry this read to avoid immediately aborting the reader too.
                    // Earlier reads can still fail validation and require the reader to re-execute.
                    // view.rs::wait_for_dependency: resume this execution, not a fresh body.
                    match scheduler
                        .wait_for_dependency(index, writer)
                        .expect("dependency invariant")
                    {
                        DependencyResult::Resolved => {}
                        DependencyResult::ExecutionHalted => {
                            return Err(ReadError { _private: () });
                        }
                        DependencyResult::Dependency(condition) => {
                            self.dependency_waits.fetch_add(1, Ordering::Relaxed);
                            let (lock, condition) = &*condition;
                            let mut status = lock.lock();
                            while matches!(*status, DependencyStatus::Unresolved) {
                                status = condition.wait(status).unwrap();
                            }
                            if !matches!(*status, DependencyStatus::Resolved) {
                                return Err(ReadError { _private: () });
                            }
                        }
                    }
                }
            }
        }
    }

    pub fn publish(
        &self,
        index: TxnIndex,
        incarnation: Incarnation,
        reads: BlockStmReads<V>,
        writes: Vec<(ObjId, V)>,
        output: O,
    ) -> Result<bool, PanicError> {
        let mut previous: HashSet<_> = self.outputs[index as usize]
            .lock()
            .as_ref()
            .map(|(_, writes)| writes.iter().map(|(key, _)| *key).collect())
            .unwrap_or_default();
        // CommitStore accepts duplicate keys. Aptos's resource write set has unique keys.
        let final_writes: HashMap<_, _> = writes.iter().map(|(key, value)| (*key, value)).collect();
        let mut revalidate_suffix = false;
        for (key, value) in final_writes {
            if !previous.remove(&key) {
                revalidate_suffix = true;
            }
            self.versions.write(
                key,
                index,
                incarnation,
                StoredValue(Some(Arc::new(value.clone()))),
            )?;
        }
        for key in previous {
            self.versions.remove(&key, index);
        }
        // TxnLastInputOutput::record publishes output, then input, before finish_execution.
        *self.outputs[index as usize].lock() = Some((output, writes));
        *self.inputs[index as usize].lock() = Some(Arc::new(reads));
        Ok(revalidate_suffix)
    }

    pub fn validate(&self, index: TxnIndex) -> bool {
        let reads = self.inputs[index as usize]
            .lock()
            .as_ref()
            .expect("published read set")
            .clone();
        reads.0.iter().all(|(key, (observed, _))| {
            matches!(self.versions.fetch_data_no_record(key, index),
                Ok(MVDataOutput::Versioned(version, _)) if version == *observed)
        })
    }

    pub fn mark_estimates(&self, index: TxnIndex) {
        let output = self.outputs[index as usize].lock();
        for (key, _) in &output.as_ref().expect("published output").1 {
            self.versions.mark_estimate(key, index);
        }
    }

    pub fn into_outputs(self) -> Vec<(O, Vec<(ObjId, V)>)> {
        self.outputs
            .into_iter()
            .map(|slot| slot.into_inner().into_inner().expect("accepted output"))
            .collect()
    }
}

#[cfg(test)]
#[path = "../../tests/support/block_stm_data.rs"]
mod tests;
