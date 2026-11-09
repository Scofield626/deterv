use tokio::sync::mpsc::{channel, Receiver, Sender};

use crate::distributed::unverified::{
    api::{PrimaryToProxyMessage, Transaction},
    primary::shared_obj_txn_forwarder::{
        PreConsensusSchedulingPolicy, SharedObjTxnForwarder, VersionAssignmentTask,
    },
    versioned_dependency_controller::VersionedDependencyController,
    DEFAULT_CHANNEL_SIZE,
};

/// A load balancer is responsible for distributing transactions to proxies.
pub struct LoadBalancer {
    /// The sender to each proxy, indexed by proxy id.
    pub proxy_connections: Vec<Sender<PrimaryToProxyMessage>>,
    /// The committed transactions, in log order.
    pub rx_committed_txns: Receiver<Transaction>,
    pub policy: PreConsensusSchedulingPolicy,
}

impl LoadBalancer {
    /// Spawns version assignment and forwarding.
    pub fn spawn(self) {
        let (version_assignment_sender, version_assignment_receiver) =
            channel(DEFAULT_CHANNEL_SIZE);
        let shared_txn_processor = SharedObjTxnForwarder {
            dependency_controller: VersionedDependencyController::new(),
            proxy_connections: self.proxy_connections,
            states_to_proxy: Default::default(),
            policy: self.policy,
        };
        tokio::spawn(
            VersionAssignmentTask::default()
                .process_version_assignments(self.rx_committed_txns, version_assignment_sender),
        );
        tokio::spawn(shared_txn_processor.process_shared_txns(version_assignment_receiver));
    }
}

#[cfg(test)]
pub(super) mod tests {
    use std::{collections::BTreeMap, sync::Arc};

    use super::*;
    use crate::distributed::unverified::{
        api::{next_value, ExecutionResults, StateStore},
        proxy::core::tests::{next_result, spawn_proxy},
    };
    use crate::unverified_rt::{ObjId, SeqNum, INITIAL_VERSION};

    fn genesis() -> BTreeMap<ObjId, u64> {
        (0..4).map(|id| (ObjId::new(id), 100 * id + 7)).collect()
    }

    /// Each transaction accesses one or two of four accounts.
    fn workload() -> Vec<Transaction> {
        (0..64)
            .map(|index| {
                let (a, b) = (ObjId::new(index % 4), ObjId::new(index * 5 / 3 % 4));
                Transaction {
                    index,
                    shared_objects: BTreeMap::from([(a, None), (b, None)]),
                }
            })
            .collect()
    }

    /// Each transaction's result and each object's final value.
    type Outcome = (BTreeMap<u64, u64>, BTreeMap<ObjId, u64>);

    pub(crate) fn execute_sequentially() -> Outcome {
        let mut state = genesis();
        let results = workload()
            .into_iter()
            .map(|transaction| {
                let ids = transaction.shared_objects.keys();
                let result = next_value(ids.clone().map(|id| state[id]));
                state.extend(ids.map(|&id| (id, result)));
                (transaction.index, result)
            })
            .collect();
        (results, state)
    }

    /// A proxy's store holding every account at `INITIAL_VERSION`.
    pub(crate) fn genesis_store() -> Arc<StateStore> {
        let store = StateStore::default();
        store.commit_objects(
            &genesis()
                .into_iter()
                .map(|(id, value)| (id, (value, SeqNum::new(INITIAL_VERSION))))
                .collect(),
        );
        Arc::new(store)
    }

    /// Sends the workload, then collects every result and each object's highest-version value.
    pub(crate) async fn execute_workload(
        tx_transactions: Sender<Transaction>,
        mut rx_results: Receiver<ExecutionResults>,
        stores: &[Arc<StateStore>],
    ) -> Outcome {
        let transactions = workload();
        let count = transactions.len();
        for transaction in transactions {
            tx_transactions.send(transaction).await.unwrap();
        }
        let mut results = BTreeMap::new();
        for _ in 0..count {
            let execution = next_result(&mut rx_results).await;
            results.insert(execution.transaction.index, execution.result);
        }
        let state = genesis()
            .into_keys()
            .map(|id| {
                let latest = stores
                    .iter()
                    .filter_map(|store| store.read_object(&id))
                    .max_by_key(|&(_, version)| version);
                (id, latest.unwrap().0)
            })
            .collect();
        (results, state)
    }

    async fn execute_on_cluster(proxies: usize, policy: PreConsensusSchedulingPolicy) -> Outcome {
        let (tx_results, rx_results) = channel(DEFAULT_CHANNEL_SIZE);
        let tx_inter_proxy_replies = Arc::default();
        let (proxy_connections, stores): (Vec<_>, Vec<_>) = (0..proxies)
            .map(|id| {
                let store = genesis_store();
                let tx = spawn_proxy(
                    id,
                    store.clone(),
                    tx_results.clone(),
                    &tx_inter_proxy_replies,
                );
                (tx, store)
            })
            .unzip();
        let (tx_committed_txns, rx_committed_txns) = channel(DEFAULT_CHANNEL_SIZE);
        LoadBalancer {
            proxy_connections,
            rx_committed_txns,
            policy,
        }
        .spawn();
        execute_workload(tx_committed_txns, rx_results, &stores).await
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn cluster_matches_sequential_execution() {
        let expected = execute_sequentially();
        for proxies in [1, 2, 4] {
            for policy in [
                PreConsensusSchedulingPolicy::LSDS,
                PreConsensusSchedulingPolicy::RSDS,
            ] {
                let outcome = execute_on_cluster(proxies, policy).await;
                assert_eq!(outcome, expected, "{proxies} proxies under {policy:?}");
            }
        }
    }
}
