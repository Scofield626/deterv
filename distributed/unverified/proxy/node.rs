use std::sync::Arc;

use dashmap::DashMap;
use tokio::sync::mpsc::{self, Sender};

use crate::distributed::unverified::{
    api::{ExecutionResults, PrimaryToProxyMessage, ProxyId, ProxyToProxyMessage, StateStore},
    listen_address,
    networking::{client::NetworkClient, server::NetworkServer},
    proxy::core::ProxyCore,
    ValidatorConfig, DEFAULT_CHANNEL_SIZE,
};

pub struct ProxyNode;

impl ProxyNode {
    pub fn start(
        id: ProxyId,
        store: Arc<StateStore>,
        tx_proxy_results: Sender<ExecutionResults>,
        config: &ValidatorConfig,
    ) {
        let (tx_transactions, rx_transactions) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
        let (tx_inter_proxy_requests, rx_inter_proxy_requests) =
            mpsc::channel(DEFAULT_CHANNEL_SIZE);
        let tx_inter_proxy_replies = Arc::new(DashMap::new());
        let our_proxy_info = &config.proxies[id];

        // Other proxies connect here to send requests and replies; nothing is sent back.
        let (tx_connections, mut rx_connections) =
            mpsc::channel::<Sender<ProxyToProxyMessage>>(DEFAULT_CHANNEL_SIZE);
        NetworkServer::new(
            listen_address(our_proxy_info.listen_proxy_address),
            tx_connections,
            tx_inter_proxy_requests,
        )
        .spawn();
        tokio::spawn(async move {
            while let Some(_new_connection) = rx_connections.recv().await {
                tracing::info!("Received new proxy connection");
            }
        });

        // The primary connects here to send transactions.
        let (tx_primary_connection, _) =
            mpsc::channel::<Sender<PrimaryToProxyMessage>>(DEFAULT_CHANNEL_SIZE);
        NetworkServer::new(
            listen_address(our_proxy_info.listen_primary_address),
            tx_primary_connection,
            tx_transactions,
        )
        .spawn();

        // Requests and replies to each other proxy go out on this proxy's own connection to it.
        for (proxy_id, proxy_info) in config.proxies.iter().enumerate() {
            if proxy_id != id {
                let (tx_replies, rx_replies) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
                tx_inter_proxy_replies.insert(proxy_id, tx_replies);
                let (tx_placeholder, _) =
                    mpsc::channel::<ProxyToProxyMessage>(DEFAULT_CHANNEL_SIZE);
                NetworkClient::new(proxy_info.listen_proxy_address, tx_placeholder, rx_replies)
                    .spawn();
            }
        }

        ProxyCore {
            id,
            store,
            rx_transactions,
            tx_results: tx_proxy_results,
            rx_inter_proxy_requests,
            tx_inter_proxy_replies,
        }
        .spawn();
    }
}
