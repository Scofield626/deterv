//! v1 execution/validation protocol, called under the runtime's state lock.
//! Unlike Aptos's atomic cursors, ordered sets select work and validation runs
//! under that lock. Transaction bodies still execute concurrently outside it.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::ObjId;

/// None identifies the initial store; Some identifies (block position, incarnation).
/// Block positions differ from application TaskIDs.
/// Incarnations advance on validation aborts; they are not per-object SeqNums.
type ReadVersion = Option<(usize, u64)>;

/// Attempt and validation counters for one Block-STM block.
#[derive(Clone, Copy, Debug, Default)]
pub struct BlockStmStats {
    pub executions: usize,
    pub validations: usize,
    pub aborts: usize,
    pub dependency_waits: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AttemptStatus {
    Ready,
    Executing,
    Waiting(usize),
    Executed,
    Accepted,
}

// Runtime bookkeeping for the current attempt, not an application transaction payload.
struct TransactionState<V, O> {
    incarnation: u64,
    status: AttemptStatus,
    // Acceptance requires validation at or after the latest required revalidation wave.
    required_wave: u64,
    validated_wave: Option<u64>,
    reads: Vec<(ObjId, ReadVersion)>,
    writes: Vec<(ObjId, V)>,
    output: Option<O>,
}

struct VersionedValue<V> {
    incarnation: u64,
    // None is an estimate. A workload's tombstone remains a concrete V.
    value: Option<V>,
}

/// Block-STM scheduling and speculative versions; physical CommitStore writes happen later.
pub(super) struct BlockStmState<V, O> {
    transactions: Vec<TransactionState<V, O>>,
    versions: HashMap<ObjId, BTreeMap<usize, VersionedValue<V>>>,
    executions: BTreeSet<usize>,
    validations: BTreeSet<usize>,
    wave: u64,
    accepted: usize,
    pub(super) stopped: bool,
    pub(super) stats: BlockStmStats,
}

impl<V: Clone, O> BlockStmState<V, O> {
    pub(super) fn new(count: usize) -> Self {
        Self {
            transactions: (0..count)
                .map(|_| TransactionState {
                    incarnation: 0,
                    status: AttemptStatus::Ready,
                    required_wave: 0,
                    validated_wave: None,
                    reads: vec![],
                    writes: vec![],
                    output: None,
                })
                .collect(),
            versions: HashMap::new(),
            executions: (0..count).collect(),
            validations: BTreeSet::new(),
            wave: 0,
            accepted: 0,
            stopped: false,
            stats: BlockStmStats::default(),
        }
    }

    fn latest_before(&self, object: ObjId, reader: usize) -> Option<(&usize, &VersionedValue<V>)> {
        self.versions.get(&object)?.range(..reader).next_back()
    }

    pub(super) fn read(
        &self,
        object: ObjId,
        reader: usize,
    ) -> Result<(ReadVersion, Option<V>), usize> {
        match self.latest_before(object, reader) {
            None => Ok((None, None)),
            Some((&writer, entry)) => match &entry.value {
                Some(value) => Ok((Some((writer, entry.incarnation)), Some(value.clone()))),
                None => Err(writer),
            },
        }
    }

    fn reads_are_valid(&self, index: usize) -> bool {
        self.transactions[index]
            .reads
            .iter()
            .all(
                |&(object, observed)| match self.latest_before(object, index) {
                    None => observed.is_none(),
                    Some((&writer, entry)) => {
                        entry.value.is_some() && observed == Some((writer, entry.incarnation))
                    }
                },
            )
    }

    fn revalidate_after(&mut self, index: usize) {
        self.wave = self.wave.checked_add(1).expect("validation wave overflow");
        for later in index + 1..self.transactions.len() {
            let transaction = &mut self.transactions[later];
            transaction.required_wave = self.wave;
            if transaction.status == AttemptStatus::Executed {
                self.validations.insert(later);
            }
        }
    }

    fn validate(&mut self, index: usize) {
        self.stats.validations += 1;
        if self.reads_are_valid(index) {
            self.transactions[index].validated_wave = Some(self.wave);
        } else {
            let transaction = &mut self.transactions[index];
            for (object, _) in &transaction.writes {
                self.versions
                    .get_mut(object)
                    .unwrap()
                    .get_mut(&index)
                    .unwrap()
                    .value = None;
            }
            transaction.incarnation = transaction
                .incarnation
                .checked_add(1)
                .expect("incarnation overflow");
            transaction.status = AttemptStatus::Ready;
            transaction.output = None;
            transaction.validated_wave = None;
            self.executions.insert(index);
            self.stats.aborts += 1;
            self.revalidate_after(index);
        }
        while self.accepted < self.transactions.len() {
            let next = &mut self.transactions[self.accepted];
            if next.status != AttemptStatus::Executed
                || !next
                    .validated_wave
                    .is_some_and(|wave| wave >= next.required_wave)
            {
                break;
            }
            next.status = AttemptStatus::Accepted;
            self.accepted += 1;
        }
    }

    /// Pick the lowest-index execution or validation, preferring validation on ties.
    pub(super) fn next_execution(&mut self) -> Option<(usize, u64)> {
        while !self.stopped {
            let execution = self.executions.first().copied();
            if let Some(&validation) = self.validations.first() {
                if execution.is_none_or(|index| validation <= index) {
                    self.validations.remove(&validation);
                    self.validate(validation);
                    continue;
                }
            }
            let index = execution?;
            self.executions.remove(&index);
            let transaction = &mut self.transactions[index];
            transaction.status = AttemptStatus::Executing;
            self.stats.executions += 1;
            return Some((index, transaction.incarnation));
        }
        None
    }

    /// Publish speculative writes from the current attempt; this does not accept or apply them.
    pub(super) fn publish_attempt(
        &mut self,
        index: usize,
        incarnation: u64,
        reads: Vec<(ObjId, ReadVersion)>,
        writes: Vec<(ObjId, V)>,
        output: O,
    ) -> bool {
        let transaction = &self.transactions[index];
        if transaction.status != AttemptStatus::Executing || transaction.incarnation != incarnation
        {
            return false;
        }
        let previous: BTreeSet<_> = transaction.writes.iter().map(|(key, _)| *key).collect();
        let current: BTreeSet<_> = writes.iter().map(|(key, _)| *key).collect();
        for object in previous.difference(&current) {
            self.versions.get_mut(object).unwrap().remove(&index);
        }
        for (object, value) in &writes {
            self.versions.entry(*object).or_default().insert(
                index,
                VersionedValue {
                    incarnation,
                    value: Some(value.clone()),
                },
            );
        }
        let transaction = &mut self.transactions[index];
        transaction.reads = reads;
        transaction.writes = writes;
        transaction.output = Some(output);
        transaction.status = AttemptStatus::Executed;
        transaction.validated_wave = None;
        self.validations.insert(index);
        if !current.is_subset(&previous) {
            self.revalidate_after(index);
        }
        for (dependent, transaction) in self.transactions.iter_mut().enumerate() {
            if transaction.status == AttemptStatus::Waiting(index) {
                transaction.status = AttemptStatus::Ready;
                self.executions.insert(dependent);
            }
        }
        true
    }

    /// Register the wait under the same lock as publication to avoid lost wakeups.
    pub(super) fn suspend(&mut self, index: usize, incarnation: u64, dependency: usize) {
        assert!(dependency < index);
        let transaction = &self.transactions[index];
        if transaction.status != AttemptStatus::Executing || transaction.incarnation != incarnation
        {
            return;
        }
        if matches!(
            self.transactions[dependency].status,
            AttemptStatus::Executed | AttemptStatus::Accepted
        ) {
            self.transactions[index].status = AttemptStatus::Ready;
            self.executions.insert(index);
        } else {
            self.transactions[index].status = AttemptStatus::Waiting(dependency);
        }
        self.stats.dependency_waits += 1;
    }

    /// All results passed ordered acceptance; the coordinator must still apply their writes.
    pub(super) fn all_accepted(&self) -> bool {
        self.accepted == self.transactions.len()
    }

    pub(super) fn into_accepted_outputs(self) -> Vec<(O, Vec<(ObjId, V)>)> {
        assert!(self.all_accepted());
        self.transactions
            .into_iter()
            .map(|transaction| (transaction.output.unwrap(), transaction.writes))
            .collect()
    }
}

#[cfg(test)]
#[path = "state_tests.rs"]
mod tests;
