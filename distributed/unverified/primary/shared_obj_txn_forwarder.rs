use std::{collections::HashMap, sync::Arc};

use dashmap::DashMap;
use tokio::sync::mpsc::{Receiver, Sender};

use crate::distributed::unverified::{
    api::{PrimaryToProxyMessage, ProxyId, RequiredStates, Transaction},
    versioned_dependency_controller::VersionedDependencyController,
};
use crate::unverified_rt::{ObjId, SeqNum, INITIAL_VERSION};

#[derive(Clone, Copy, Debug)]
pub enum PreConsensusSchedulingPolicy {
    /// Route to the proxy holding the most input states.
    LSDS,
    /// Route round robin.
    RSDS,
}

#[derive(Default)]
pub(crate) struct VersionAssignmentTask {
    /// Each shared object's current version.
    shared_object_versions: HashMap<ObjId, SeqNum>,
}

impl VersionAssignmentTask {
    pub(crate) async fn process_version_assignments(
        mut self,
        mut shared_txn_receiver: Receiver<Transaction>,
        sender: Sender<(Transaction, Vec<(ObjId, SeqNum)>)>,
    ) {
        while let Some(mut transaction) = shared_txn_receiver.recv().await {
            let required_versions = self.assign_shared_object_versions(&mut transaction);
            if sender.send((transaction, required_versions)).await.is_err() {
                tracing::error!("Failed to send transaction to SharedObjTxnForwarder");
            }
        }
    }

    /// Assigns each shared object its current version, then advances that version by one.
    fn assign_shared_object_versions(
        &mut self,
        transaction: &mut Transaction,
    ) -> Vec<(ObjId, SeqNum)> {
        transaction
            .shared_objects
            .iter_mut()
            .map(|(&id, version)| {
                let current = self
                    .shared_object_versions
                    .entry(id)
                    .or_insert(SeqNum::new(INITIAL_VERSION));
                let assigned = *current;
                *current = assigned.next();
                *version = Some(assigned);
                (id, assigned)
            })
            .collect()
    }
}

/// Forwards each transaction to a proxy, with the proxies holding its input states.
pub(crate) struct SharedObjTxnForwarder {
    pub(crate) dependency_controller: VersionedDependencyController,
    pub(crate) proxy_connections: Vec<Sender<PrimaryToProxyMessage>>,
    /// The proxy that produces each `(object, version)`.
    pub(crate) states_to_proxy: DashMap<(ObjId, SeqNum), ProxyId>,
    pub(crate) policy: PreConsensusSchedulingPolicy,
}

impl SharedObjTxnForwarder {
    pub(crate) async fn process_shared_txns(
        self,
        mut shared_txn_receiver: Receiver<(Transaction, Vec<(ObjId, SeqNum)>)>,
    ) {
        let forwarder = Arc::new(self);
        let mut counter = 0;
        while let Some((transaction, required_versions)) = shared_txn_receiver.recv().await {
            tokio::spawn(forwarder.clone().process_forwarding_task(
                transaction,
                required_versions,
                counter,
            ));
            counter += 1;
        }
    }

    /// Waits until the producers of the input states are forwarded and recorded as their owners,
    /// then forwards the transaction.
    async fn process_forwarding_task(
        self: Arc<Self>,
        transaction: Transaction,
        required_versions: Vec<(ObjId, SeqNum)>,
        counter: usize,
    ) {
        let (prior_handles, current_handles) =
            self.dependency_controller.get_prior_dependency_and_update(
                self.dependency_controller.next_task_id(),
                required_versions.clone(),
                false,
                false,
            );
        for prior_notify in prior_handles {
            prior_notify.notified().await;
        }
        self.dependency_controller
            .remove_dependency(required_versions.clone());

        let proxy_id = match self.policy {
            PreConsensusSchedulingPolicy::LSDS => {
                self.get_proxy_for_shared_objects_most_states(&required_versions, counter)
            }
            PreConsensusSchedulingPolicy::RSDS => counter % self.proxy_connections.len(),
        };
        let stateful_missing_states =
            self.get_missing_states_for_transaction(required_versions, proxy_id);
        let msg = PrimaryToProxyMessage::CombinedTxn(transaction, stateful_missing_states);
        if self.proxy_connections[proxy_id].send(msg).await.is_err() {
            tracing::error!("Failed to send transaction to proxy {proxy_id}");
        }

        for notify in current_handles {
            notify.notify_one();
        }
    }

    /// Picks the proxy holding the most input states, breaking ties by `txn_cnt`.
    fn get_proxy_for_shared_objects_most_states(
        &self,
        required_versions: &[(ObjId, SeqNum)],
        txn_cnt: usize,
    ) -> ProxyId {
        if required_versions.is_empty() {
            return 0;
        }
        let mut proxy_state_counts = vec![0; self.proxy_connections.len()];
        for state in required_versions {
            if let Some(proxy_index) = self.states_to_proxy.get(state) {
                proxy_state_counts[*proxy_index] += 1;
            }
        }
        let max_count = proxy_state_counts.iter().copied().max().unwrap_or_default();
        let best_proxies: Vec<_> = (0..proxy_state_counts.len())
            .filter(|&index| proxy_state_counts[index] == max_count)
            .collect();
        best_proxies[txn_cnt % best_proxies.len()]
    }

    /// Pairs each input state with the proxy holding it, or `None` if `proxy_index` holds it,
    /// and records `proxy_index` as the owner of each input's next version.
    fn get_missing_states_for_transaction(
        &self,
        required_versions: Vec<(ObjId, SeqNum)>,
        proxy_index: ProxyId,
    ) -> RequiredStates {
        required_versions
            .into_iter()
            .map(|(object_id, seq_num)| {
                let previous_owner = self
                    .states_to_proxy
                    .remove(&(object_id, seq_num))
                    .map(|(_, owner)| owner)
                    .filter(|&owner| owner != proxy_index);
                self.states_to_proxy
                    .insert((object_id, seq_num.next()), proxy_index);
                ((object_id, seq_num), previous_owner)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use tokio::sync::mpsc::channel;

    use super::*;

    #[test]
    fn lsds_picks_the_proxy_holding_most_states() {
        let forwarder = SharedObjTxnForwarder {
            dependency_controller: VersionedDependencyController::new(),
            proxy_connections: vec![channel(1).0; 2],
            states_to_proxy: DashMap::new(),
            policy: PreConsensusSchedulingPolicy::LSDS,
        };
        let states: Vec<_> = (0..3).map(|id| (ObjId::new(id), SeqNum::new(3))).collect();
        for (&state, owner) in states.iter().zip([1, 0, 1]) {
            forwarder.states_to_proxy.insert(state, owner);
        }
        assert_eq!(
            forwarder.get_proxy_for_shared_objects_most_states(&states, 0),
            1
        );
    }
}
