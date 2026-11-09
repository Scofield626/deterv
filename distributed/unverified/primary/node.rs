use tokio::sync::mpsc::{self, Receiver, Sender};

use crate::distributed::unverified::{
    listen_address,
    networking::{client::NetworkClient, server::NetworkServer},
    primary::{shared_obj_txn_forwarder::PreConsensusSchedulingPolicy, LoadBalancer},
    ValidatorConfig, DEFAULT_CHANNEL_SIZE,
};

pub struct PrimaryNode {
    /// The receiver for client connections. These channels can be used to reply to the clients.
    pub rx_client_connections: Receiver<Sender<()>>,
}

impl PrimaryNode {
    pub fn start(config: &ValidatorConfig, policy: PreConsensusSchedulingPolicy) -> Self {
        let (tx_client_connections, rx_client_connections) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
        let (tx_committed_txns, rx_committed_txns) = mpsc::channel(DEFAULT_CHANNEL_SIZE);

        // Connect to each proxy server.
        let proxy_connections = config
            .proxies
            .iter()
            .map(|proxy_info| {
                let (tx_proxy, rx_proxy) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
                NetworkClient::new(
                    proxy_info.listen_primary_address,
                    tx_proxy.clone(),
                    rx_proxy,
                )
                .spawn();
                tx_proxy
            })
            .collect();

        LoadBalancer {
            proxy_connections,
            rx_committed_txns,
            policy,
        }
        .spawn();

        // Client transactions are committed in the order they arrive.
        NetworkServer::new(
            listen_address(config.client_server_address),
            tx_client_connections,
            tx_committed_txns,
        )
        .spawn();

        Self {
            rx_client_connections,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::distributed::unverified::{
        get_test_address,
        primary::load_balancer::tests::{execute_sequentially, execute_workload, genesis_store},
        proxy::node::ProxyNode,
        ProxyInfo,
    };

    #[tokio::test(flavor = "multi_thread")]
    async fn execute_transactions() {
        let config = ValidatorConfig {
            client_server_address: get_test_address(),
            proxies: (0..2)
                .map(|_| ProxyInfo {
                    listen_proxy_address: get_test_address(),
                    listen_primary_address: get_test_address(),
                })
                .collect(),
        };
        let (tx_results, rx_results) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
        let stores: Vec<_> = (0..config.proxies.len())
            .map(|proxy_id| {
                let store = genesis_store();
                ProxyNode::start(proxy_id, store.clone(), tx_results.clone(), &config);
                store
            })
            .collect();
        // Round-robin placement makes proxies pull states from each other.
        let _primary = PrimaryNode::start(&config, PreConsensusSchedulingPolicy::RSDS);

        let (tx_unused, _rx_unused) = mpsc::channel(1);
        let (tx_transactions, rx_transactions) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
        NetworkClient::<(), _>::new(config.client_server_address, tx_unused, rx_transactions)
            .spawn();
        assert_eq!(
            execute_workload(tx_transactions, rx_results, &stores).await,
            execute_sequentially()
        );
    }
}
