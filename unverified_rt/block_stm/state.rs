//! v1 execution/validation protocol, called under the runtime's state lock.
//! Unlike Aptos's atomic cursors, ordered sets select work and validation runs
//! under that lock. Transaction bodies still execute concurrently outside it.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::ObjId;

pub(super) type Version = Option<(usize, u64)>;
pub(super) type Reads = Vec<(ObjId, Version)>;

#[derive(Clone, Copy, Debug, Default)]
pub struct ExecutionStats {
    pub executions: usize,
    pub validations: usize,
    pub aborts: usize,
    pub dependency_waits: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Status {
    Ready,
    Executing,
    Waiting(usize),
    Executed,
    Committed,
}

struct Transaction<V, O> {
    incarnation: u64,
    status: Status,
    required_wave: u64,
    validated_wave: Option<u64>,
    reads: Reads,
    writes: Vec<(ObjId, V)>,
    output: Option<O>,
}

struct Entry<V> {
    incarnation: u64,
    // None is an estimate. A workload's tombstone remains a concrete V.
    value: Option<V>,
}

pub(super) struct State<V, O> {
    transactions: Vec<Transaction<V, O>>,
    values: HashMap<ObjId, BTreeMap<usize, Entry<V>>>,
    executions: BTreeSet<usize>,
    validations: BTreeSet<usize>,
    wave: u64,
    committed: usize,
    pub stopped: bool,
    pub stats: ExecutionStats,
}

impl<V: Clone, O> State<V, O> {
    pub fn new(count: usize) -> Self {
        Self {
            transactions: (0..count)
                .map(|_| Transaction {
                    incarnation: 0,
                    status: Status::Ready,
                    required_wave: 0,
                    validated_wave: None,
                    reads: vec![],
                    writes: vec![],
                    output: None,
                })
                .collect(),
            values: HashMap::new(),
            executions: (0..count).collect(),
            validations: BTreeSet::new(),
            wave: 0,
            committed: 0,
            stopped: false,
            stats: ExecutionStats::default(),
        }
    }

    fn latest(&self, object: ObjId, reader: usize) -> Option<(&usize, &Entry<V>)> {
        self.values.get(&object)?.range(..reader).next_back()
    }

    pub fn read(&self, object: ObjId, reader: usize) -> Result<(Version, Option<V>), usize> {
        match self.latest(object, reader) {
            None => Ok((None, None)),
            Some((&writer, entry)) => match &entry.value {
                Some(value) => Ok((Some((writer, entry.incarnation)), Some(value.clone()))),
                None => Err(writer),
            },
        }
    }

    fn valid(&self, index: usize) -> bool {
        self.transactions[index]
            .reads
            .iter()
            .all(|&(object, observed)| match self.latest(object, index) {
                None => observed.is_none(),
                Some((&writer, entry)) => {
                    entry.value.is_some() && observed == Some((writer, entry.incarnation))
                }
            })
    }

    fn revalidate_after(&mut self, index: usize) {
        self.wave = self.wave.checked_add(1).expect("validation wave overflow");
        for later in index + 1..self.transactions.len() {
            let transaction = &mut self.transactions[later];
            transaction.required_wave = self.wave;
            if transaction.status == Status::Executed {
                self.validations.insert(later);
            }
        }
    }

    fn validate(&mut self, index: usize) {
        self.stats.validations += 1;
        if self.valid(index) {
            self.transactions[index].validated_wave = Some(self.wave);
        } else {
            let transaction = &mut self.transactions[index];
            for (object, _) in &transaction.writes {
                self.values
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
            transaction.status = Status::Ready;
            transaction.output = None;
            transaction.validated_wave = None;
            self.executions.insert(index);
            self.stats.aborts += 1;
            self.revalidate_after(index);
        }
        while self.committed < self.transactions.len() {
            let next = &mut self.transactions[self.committed];
            if next.status != Status::Executed
                || !next
                    .validated_wave
                    .is_some_and(|wave| wave >= next.required_wave)
            {
                break;
            }
            next.status = Status::Committed;
            self.committed += 1;
        }
    }

    /// Pick the lowest-index execution or validation, preferring validation on ties.
    pub fn next_execution(&mut self) -> Option<(usize, u64)> {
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
            transaction.status = Status::Executing;
            self.stats.executions += 1;
            return Some((index, transaction.incarnation));
        }
        None
    }

    pub fn finish(
        &mut self,
        index: usize,
        incarnation: u64,
        reads: Reads,
        writes: Vec<(ObjId, V)>,
        output: O,
    ) -> bool {
        let transaction = &self.transactions[index];
        if transaction.status != Status::Executing || transaction.incarnation != incarnation {
            return false;
        }
        let previous: BTreeSet<_> = transaction.writes.iter().map(|(key, _)| *key).collect();
        let current: BTreeSet<_> = writes.iter().map(|(key, _)| *key).collect();
        for object in previous.difference(&current) {
            self.values.get_mut(object).unwrap().remove(&index);
        }
        for (object, value) in &writes {
            self.values.entry(*object).or_default().insert(
                index,
                Entry {
                    incarnation,
                    value: Some(value.clone()),
                },
            );
        }
        let transaction = &mut self.transactions[index];
        transaction.reads = reads;
        transaction.writes = writes;
        transaction.output = Some(output);
        transaction.status = Status::Executed;
        transaction.validated_wave = None;
        self.validations.insert(index);
        if !current.is_subset(&previous) {
            self.revalidate_after(index);
        }
        for (dependent, transaction) in self.transactions.iter_mut().enumerate() {
            if transaction.status == Status::Waiting(index) {
                transaction.status = Status::Ready;
                self.executions.insert(dependent);
            }
        }
        true
    }

    /// Register the wait under the same lock as publication to avoid lost wakeups.
    pub fn suspend(&mut self, index: usize, incarnation: u64, dependency: usize) {
        assert!(dependency < index);
        let transaction = &self.transactions[index];
        if transaction.status != Status::Executing || transaction.incarnation != incarnation {
            return;
        }
        if matches!(
            self.transactions[dependency].status,
            Status::Executed | Status::Committed
        ) {
            self.transactions[index].status = Status::Ready;
            self.executions.insert(index);
        } else {
            self.transactions[index].status = Status::Waiting(dependency);
        }
        self.stats.dependency_waits += 1;
    }

    pub fn done(&self) -> bool {
        self.committed == self.transactions.len()
    }

    pub fn into_outputs(self) -> Vec<(O, Vec<(ObjId, V)>)> {
        assert!(self.done());
        self.transactions
            .into_iter()
            .map(|t| (t.output.unwrap(), t.writes))
            .collect()
    }
}

#[cfg(test)]
#[path = "state_tests.rs"]
mod tests;
