//! Remora's stateful messages, transaction, and object store with deterv's types.
use std::collections::BTreeMap;

use dashmap::{mapref::entry::Entry, DashMap};
use serde::{Deserialize, Serialize};

use crate::unverified_rt::{ObjId, SeqNum};

pub type ProxyId = usize;

/// The value a transaction writes to every input, and its result: one above the wrapping sum of
/// its input values. A transaction writes all its inputs.
pub fn next_value(values: impl IntoIterator<Item = u64>) -> u64 {
    values.into_iter().fold(1, u64::wrapping_add)
}

#[derive(Serialize, Deserialize)]
pub struct Transaction {
    /// The transaction's position in the consensus log.
    pub index: u64,
    /// The task's input objects, with the versions the primary assigns.
    pub shared_objects: BTreeMap<ObjId, Option<SeqNum>>,
}

/// Objects with their values and versions.
pub type NewStates = BTreeMap<ObjId, (u64, SeqNum)>;

pub struct ExecutionResults {
    pub transaction: Transaction,
    pub result: u64,
    pub new_state: NewStates,
}

/// Each input version, with the proxy to pull it from, or `None` if the receiving proxy holds it.
pub type RequiredStates = Vec<((ObjId, SeqNum), Option<ProxyId>)>;

#[derive(Serialize, Deserialize)]
pub enum PrimaryToProxyMessage {
    CombinedTxn(Transaction, RequiredStates),
}

#[derive(Serialize, Deserialize)]
pub enum InterProxyRequest {
    Stateful(ProxyId, Vec<(ObjId, SeqNum)>),
}

#[derive(Serialize, Deserialize)]
pub enum InterProxyReply {
    Stateful(NewStates),
}

#[derive(Serialize, Deserialize)]
pub enum ProxyToProxyMessage {
    Request(InterProxyRequest),
    Reply(InterProxyReply),
}

/// A proxy's objects, each with its value and version.
#[derive(Default)]
pub struct StateStore(DashMap<ObjId, (u64, SeqNum)>);

impl StateStore {
    pub fn read_object(&self, id: &ObjId) -> Option<(u64, SeqNum)> {
        self.0.get(id).map(|object| *object)
    }

    /// Install a fetched copy only if it advances this slot. The check and write
    /// share a map entry lock, so a late reply cannot roll back a newer copy.
    pub(crate) fn import_object(&self, id: ObjId, object: (u64, SeqNum)) -> bool {
        match self.0.entry(id) {
            Entry::Occupied(mut entry) if entry.get().1 < object.1 => {
                entry.insert(object);
                true
            }
            Entry::Vacant(entry) => {
                entry.insert(object);
                true
            }
            _ => false,
        }
    }

    pub fn commit_objects(&self, new_state: &NewStates) {
        for (&id, &object) in new_state {
            self.0.insert(id, object);
        }
    }
}
