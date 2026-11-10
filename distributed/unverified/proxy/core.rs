use std::sync::Arc;

use dashmap::DashMap;
use tokio::sync::{
    mpsc::{Receiver, Sender},
    Notify,
};

use crate::distributed::unverified::{
    api::{
        next_value, ExecutionResults, InterProxyReply, InterProxyRequest, NewStates,
        PrimaryToProxyMessage, ProxyId, ProxyToProxyMessage, RequiredStates, StateStore,
        Transaction,
    },
    versioned_dependency_controller::VersionedDependencyController,
};
use crate::unverified_rt::{ObjId, SeqNum};

/// Reads each input once and returns the inputs if every one is stored at its assigned version.
fn pre_execute_check(store: &StateStore, transaction: &Transaction) -> Option<NewStates> {
    transaction
        .shared_objects
        .iter()
        .map(|(&id, &version)| {
            let object = store.read_object(&id)?;
            (Some(object.1) == version).then_some((id, object))
        })
        .collect()
}

/// Writes every checked input with the next value at its version + 1.
fn execute(store: &StateStore, transaction: Transaction, inputs: NewStates) -> ExecutionResults {
    let result = next_value(inputs.values().map(|&(value, _)| value));
    let new_state: NewStates = inputs
        .into_iter()
        .map(|(id, (_, version))| (id, (result, version.next())))
        .collect();
    store.commit_objects(&new_state);
    ExecutionResults {
        transaction,
        result,
        new_state,
    }
}

struct PrimaryMessageProcessor {
    id: ProxyId,
    store: Arc<StateStore>,
    tx_results: Sender<ExecutionResults>,
    tx_inter_proxy_replies: Arc<DashMap<ProxyId, Sender<ProxyToProxyMessage>>>,
    stateful_controller: Arc<VersionedDependencyController>,
    pending_imports: Arc<DashMap<(ObjId, SeqNum), ()>>,
}

impl PrimaryMessageProcessor {
    async fn handle_primary_message(&self, message: PrimaryToProxyMessage) {
        let PrimaryToProxyMessage::CombinedTxn(transaction, required_states) = message;
        self.schedule_stateful_transaction(transaction, required_states)
            .await;
    }

    /// Requests each missing state from the proxy holding it, then spawns the transaction.
    async fn schedule_stateful_transaction(
        &self,
        transaction: Transaction,
        required_states: RequiredStates,
    ) {
        for &(state, proxy_id) in &required_states {
            if let Some(proxy_id) = proxy_id {
                assert_ne!(proxy_id, self.id);
                self.pending_imports.insert(state, ());
                let request = InterProxyRequest::Stateful(self.id, vec![state]);
                ProxyMessageProcessor::send_msg_to_proxy(
                    &self.tx_inter_proxy_replies,
                    proxy_id,
                    ProxyToProxyMessage::Request(request),
                )
                .await;
            }
        }
        self.spawn_stateful_txn(transaction, required_states);
    }

    fn get_dependencies(
        obj_ids: &[(ObjId, SeqNum)],
        stateful_controller: &VersionedDependencyController,
    ) -> (Vec<Arc<Notify>>, Vec<Arc<Notify>>) {
        stateful_controller.get_prior_dependency_and_update(
            stateful_controller.next_task_id(),
            obj_ids.to_vec(),
            false,
            false,
        )
    }

    fn spawn_stateful_txn(&self, transaction: Transaction, required_states: RequiredStates) {
        let id = self.id;
        let store = self.store.clone();
        let tx_results = self.tx_results.clone();
        let stateful_controller = self.stateful_controller.clone();
        tokio::spawn(async move {
            let obj_ids: Vec<_> = required_states.iter().map(|(state, _)| *state).collect();
            let (prior_handles, current_handles) =
                Self::get_dependencies(&obj_ids, &stateful_controller);
            for prior_notify in prior_handles {
                prior_notify.notified().await;
            }
            stateful_controller.remove_dependency(obj_ids);

            let index = transaction.index;
            let execution_result = pre_execute_check(&store, &transaction)
                .map(|inputs| execute(&store, transaction, inputs));
            match execution_result {
                Some(execution_result) => {
                    for notify in current_handles {
                        notify.notify_one();
                    }
                    let _ = tx_results.send(execution_result).await;
                }
                None => tracing::warn!("Proxy {id} skipped execution for transaction {index}"),
            }
        });
    }
}

struct ProxyMessageProcessor {
    store: Arc<StateStore>,
    tx_inter_proxy_replies: Arc<DashMap<ProxyId, Sender<ProxyToProxyMessage>>>,
    stateful_controller: Arc<VersionedDependencyController>,
    pending_imports: Arc<DashMap<(ObjId, SeqNum), ()>>,
}

impl ProxyMessageProcessor {
    fn handle_proxy_message(&self, message: ProxyToProxyMessage) {
        match message {
            ProxyToProxyMessage::Request(InterProxyRequest::Stateful(
                proxy_id,
                requested_states,
            )) => self.handle_stateful_request(proxy_id, requested_states),
            ProxyToProxyMessage::Reply(InterProxyReply::Stateful(objects)) => {
                self.handle_stateful_reply(objects)
            }
        }
    }

    fn handle_stateful_reply(&self, objects: NewStates) {
        for (id, object) in objects {
            // A reply carries a value fact, not permission to overwrite the store.
            // Consume the locally issued permit before attempting the write.
            if self.pending_imports.remove(&(id, object.1)).is_none() {
                continue;
            }
            if self.store.import_object(id, object) {
                self.stateful_controller.signal_import(id, object.1);
            }
        }
    }

    fn handle_stateful_request(&self, proxy_id: ProxyId, requested_states: Vec<(ObjId, SeqNum)>) {
        // The latest transaction writing each requested state must commit first.
        let (prior_handles, _) = self.stateful_controller.get_prior_dependency_and_update(
            self.stateful_controller.next_task_id(),
            requested_states.clone(),
            false,
            true,
        );
        let tx_inter_proxy_replies = self.tx_inter_proxy_replies.clone();
        let store = self.store.clone();
        let stateful_controller = self.stateful_controller.clone();
        tokio::spawn(async move {
            for prior_notify in prior_handles {
                prior_notify.notified().await;
            }
            let objects = requested_states
                .iter()
                .filter_map(|&(id, version)| {
                    store
                        .read_object(&id)
                        .filter(|object| object.1 == version)
                        .map(|object| (id, object))
                })
                .collect();
            stateful_controller.remove_dependency(requested_states);
            Self::send_msg_to_proxy(
                &tx_inter_proxy_replies,
                proxy_id,
                ProxyToProxyMessage::Reply(InterProxyReply::Stateful(objects)),
            )
            .await;
        });
    }

    async fn send_msg_to_proxy(
        tx_inter_proxy_replies: &DashMap<ProxyId, Sender<ProxyToProxyMessage>>,
        proxy_id: ProxyId,
        message: ProxyToProxyMessage,
    ) {
        let Some(tx) = tx_inter_proxy_replies.get(&proxy_id).map(|tx| tx.clone()) else {
            tracing::warn!("No connection found for proxy {proxy_id}");
            return;
        };
        if tx.send(message).await.is_err() {
            tracing::warn!("Failed to send message to proxy {proxy_id}, connection may be lost");
        }
    }
}

/// A proxy is responsible for pre-executing transactions.
pub struct ProxyCore {
    pub id: ProxyId,
    pub store: Arc<StateStore>,
    pub rx_transactions: Receiver<PrimaryToProxyMessage>,
    pub tx_results: Sender<ExecutionResults>,
    pub rx_inter_proxy_requests: Receiver<ProxyToProxyMessage>,
    pub tx_inter_proxy_replies: Arc<DashMap<ProxyId, Sender<ProxyToProxyMessage>>>,
}

impl ProxyCore {
    /// Spawns the handlers of primary messages and of inter-proxy messages.
    pub fn spawn(mut self) {
        let stateful_controller = Arc::new(VersionedDependencyController::new());
        let pending_imports = Arc::new(DashMap::new());
        let primary_processor = PrimaryMessageProcessor {
            id: self.id,
            store: self.store.clone(),
            tx_results: self.tx_results,
            tx_inter_proxy_replies: self.tx_inter_proxy_replies.clone(),
            stateful_controller: stateful_controller.clone(),
            pending_imports: pending_imports.clone(),
        };
        let proxy_processor = ProxyMessageProcessor {
            store: self.store,
            tx_inter_proxy_replies: self.tx_inter_proxy_replies,
            stateful_controller,
            pending_imports,
        };
        tokio::spawn(async move {
            while let Some(message) = self.rx_transactions.recv().await {
                primary_processor.handle_primary_message(message).await;
            }
        });
        tokio::spawn(async move {
            while let Some(message) = self.rx_inter_proxy_requests.recv().await {
                proxy_processor.handle_proxy_message(message);
            }
        });
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::{collections::BTreeMap, time::Duration};

    use tokio::{sync::mpsc::channel, time::timeout};

    use super::*;
    use crate::distributed::unverified::DEFAULT_CHANNEL_SIZE;
    use crate::unverified_rt::INITIAL_VERSION;

    /// Object 1 with `value` at `version`.
    fn state(value: u64, version: u64) -> NewStates {
        BTreeMap::from([(ObjId::new(1), (value, SeqNum::new(version)))])
    }

    /// Accesses object 1 at `version`, pulled from `proxy_id`.
    fn txn(index: u64, version: u64, proxy_id: Option<ProxyId>) -> PrimaryToProxyMessage {
        let (o, version) = (ObjId::new(1), SeqNum::new(version));
        let transaction = Transaction {
            index,
            shared_objects: BTreeMap::from([(o, Some(version))]),
        };
        PrimaryToProxyMessage::CombinedTxn(transaction, vec![((o, version), proxy_id)])
    }

    pub(crate) fn spawn_proxy(
        id: ProxyId,
        store: Arc<StateStore>,
        tx_results: Sender<ExecutionResults>,
        tx_inter_proxy_replies: &Arc<DashMap<ProxyId, Sender<ProxyToProxyMessage>>>,
    ) -> Sender<PrimaryToProxyMessage> {
        let (tx_transactions, rx_transactions) = channel(DEFAULT_CHANNEL_SIZE);
        let (tx_inter_proxy_requests, rx_inter_proxy_requests) = channel(DEFAULT_CHANNEL_SIZE);
        tx_inter_proxy_replies.insert(id, tx_inter_proxy_requests);
        ProxyCore {
            id,
            store,
            rx_transactions,
            tx_results,
            rx_inter_proxy_requests,
            tx_inter_proxy_replies: tx_inter_proxy_replies.clone(),
        }
        .spawn();
        tx_transactions
    }

    pub(crate) async fn next_result(
        rx_results: &mut Receiver<ExecutionResults>,
    ) -> ExecutionResults {
        timeout(Duration::from_secs(10), rx_results.recv())
            .await
            .expect("no result arrived")
            .unwrap()
    }

    fn reply_processor() -> ProxyMessageProcessor {
        ProxyMessageProcessor {
            store: Arc::default(),
            tx_inter_proxy_replies: Arc::default(),
            stateful_controller: Arc::default(),
            pending_imports: Arc::default(),
        }
    }

    #[tokio::test]
    async fn replies_require_permits_and_signal_each_objects_version() {
        let processor = reply_processor();
        let (a, b) = (ObjId::new(1), ObjId::new(2));
        processor.handle_stateful_reply(NewStates::new());
        processor.handle_stateful_reply(state(99, 3));
        assert_eq!(processor.store.read_object(&a), None);
        assert!(!processor
            .stateful_controller
            .has_task_for_object(&a, SeqNum::new(3)));

        let objects = BTreeMap::from([(a, (10, SeqNum::new(3))), (b, (20, SeqNum::new(7)))]);
        for (&id, &(_, version)) in &objects {
            processor.pending_imports.insert((id, version), ());
        }
        processor.handle_stateful_reply(objects.clone());
        for (&id, &object) in &objects {
            assert_eq!(processor.store.read_object(&id), Some(object));
            let (prior, _) = processor
                .stateful_controller
                .get_prior_dependency_and_update(
                    processor.stateful_controller.next_task_id(),
                    vec![(id, object.1)],
                    false,
                    true,
                );
            timeout(Duration::from_secs(1), prior[0].notified())
                .await
                .unwrap();
            // A duplicate cannot publish a second wakeup, even before the next commit.
            processor.handle_stateful_reply(objects.clone());
            assert!(timeout(Duration::from_millis(10), prior[0].notified())
                .await
                .is_err());
        }
        assert!(processor.pending_imports.is_empty());
    }

    #[test]
    fn late_permitted_reply_cannot_overwrite_newer_local_state() {
        let processor = reply_processor();
        let id = ObjId::new(1);
        processor.pending_imports.insert((id, SeqNum::new(3)), ());
        processor.store.commit_objects(&state(20, 5));
        processor.handle_stateful_reply(state(10, 3));
        assert_eq!(processor.store.read_object(&id), Some((20, SeqNum::new(5))));
        assert!(processor.pending_imports.is_empty());
        assert!(!processor
            .stateful_controller
            .has_task_for_object(&id, SeqNum::new(3)));
    }

    #[test]
    fn equal_version_and_wrong_version_replies_do_not_write_or_signal() {
        let processor = reply_processor();
        let id = ObjId::new(1);
        processor.pending_imports.insert((id, SeqNum::new(3)), ());
        processor.handle_stateful_reply(state(90, 4));
        assert!(processor
            .pending_imports
            .contains_key(&(id, SeqNum::new(3))));
        processor.store.commit_objects(&state(10, 3));
        processor.handle_stateful_reply(state(90, 3));
        assert_eq!(processor.store.read_object(&id), Some((10, SeqNum::new(3))));
        assert!(!processor
            .stateful_controller
            .has_task_for_object(&id, SeqNum::new(3)));
        processor.handle_stateful_reply(state(0, 0));
    }

    #[tokio::test]
    async fn permit_exists_before_request_is_observable() {
        let processor = reply_processor();
        let (tx, mut rx) = channel(1);
        tx.send(ProxyToProxyMessage::Reply(InterProxyReply::Stateful(
            NewStates::new(),
        )))
        .await
        .unwrap();
        processor.tx_inter_proxy_replies.insert(1, tx);
        let (tx_results, _rx_results) = channel(1);
        let primary = PrimaryMessageProcessor {
            id: 0,
            store: processor.store.clone(),
            tx_results,
            tx_inter_proxy_replies: processor.tx_inter_proxy_replies.clone(),
            stateful_controller: processor.stateful_controller.clone(),
            pending_imports: processor.pending_imports.clone(),
        };
        let PrimaryToProxyMessage::CombinedTxn(transaction, required) = txn(0, 3, Some(1));
        let mut schedule = Box::pin(primary.schedule_stateful_transaction(transaction, required));
        assert!(futures::poll!(schedule.as_mut()).is_pending());
        assert!(processor
            .pending_imports
            .contains_key(&(ObjId::new(1), SeqNum::new(3))));
        rx.recv().await.unwrap(); // Unblock send only after checking the permit.
        schedule.await;
        assert!(matches!(
            rx.recv().await,
            Some(ProxyToProxyMessage::Request(_))
        ));
        assert!(processor
            .pending_imports
            .contains_key(&(ObjId::new(1), SeqNum::new(3))));
    }

    #[tokio::test]
    async fn stateful_transaction_pulls_state_from_another_proxy() {
        let ((tx_results0, mut rx_results0), (tx_results1, mut rx_results1)) =
            (channel(1), channel(1));
        let tx_inter_proxy_replies = Arc::default();
        let store0 = Arc::new(StateStore::default());
        store0.commit_objects(&state(5, INITIAL_VERSION));
        let tx0 = spawn_proxy(0, store0, tx_results0, &tx_inter_proxy_replies);
        let tx1 = spawn_proxy(1, Arc::default(), tx_results1, &tx_inter_proxy_replies);

        // Proxy 1 requests version 3 before proxy 0 produces it.
        tx1.send(txn(1, 3, Some(0))).await.unwrap();
        tokio::task::yield_now().await;
        tx0.send(txn(0, 2, None)).await.unwrap();
        let execution = next_result(&mut rx_results0).await;
        assert_eq!((execution.result, execution.new_state), (6, state(6, 3)));
        let execution = next_result(&mut rx_results1).await;
        assert_eq!((execution.result, execution.new_state), (7, state(7, 4)));
    }

    #[test]
    fn execution_uses_the_checked_values() {
        let o2 = ObjId::new(2);
        let store = StateStore::default();
        store.commit_objects(&state(5, 3));
        store.commit_objects(&BTreeMap::from([(o2, (2, SeqNum::new(7)))]));
        let PrimaryToProxyMessage::CombinedTxn(mut transaction, _) = txn(0, 3, None);
        transaction.shared_objects.insert(o2, Some(SeqNum::new(7)));
        let inputs = pre_execute_check(&store, &transaction).unwrap();
        // A duplicate of an earlier reply lands after the check and reverts object 1 to version 2.
        store.commit_objects(&state(7, INITIAL_VERSION));
        let execution = execute(&store, transaction, inputs);
        // Each input is written at its own version + 1.
        let mut expected = state(8, 4);
        expected.insert(o2, (8, SeqNum::new(8)));
        assert_eq!((execution.result, execution.new_state), (8, expected));
    }

    #[tokio::test]
    async fn failed_execution_does_not_publish_output() {
        let controller = Arc::new(VersionedDependencyController::new());
        let (_, outputs) = controller.get_prior_dependency_and_update(
            controller.next_task_id(),
            vec![(ObjId::new(1), SeqNum::new(INITIAL_VERSION))],
            true,
            false,
        );
        let (tx_results, mut rx_results) = channel(1);
        let primary = PrimaryMessageProcessor {
            id: 0,
            store: Arc::default(),
            tx_results,
            tx_inter_proxy_replies: Arc::default(),
            stateful_controller: controller,
            pending_imports: Arc::default(),
        };
        let PrimaryToProxyMessage::CombinedTxn(transaction, required) =
            txn(0, INITIAL_VERSION, None);
        primary.spawn_stateful_txn(transaction, required);
        drop(primary);
        // Closing the last results sender synchronizes with the failed task's exit.
        assert!(timeout(Duration::from_secs(1), rx_results.recv())
            .await
            .unwrap()
            .is_none());
        let mut notified = Box::pin(outputs[0].notified());
        assert!(futures::poll!(notified.as_mut()).is_pending());
    }

    #[tokio::test]
    async fn version_mismatch_records_no_result() {
        let store = Arc::new(StateStore::default());
        store.commit_objects(&state(5, 3));
        let (tx_results, mut rx_results) = channel(1);
        let tx = spawn_proxy(0, store, tx_results, &Arc::default());
        tx.send(txn(0, INITIAL_VERSION, None)).await.unwrap();
        drop(tx);
        let received = timeout(Duration::from_secs(10), rx_results.recv()).await;
        assert!(matches!(received, Ok(None)));
    }
}
