// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use std::{io, net::SocketAddr, time::Duration};

use serde::{de::DeserializeOwned, Serialize};
use tokio::{
    net::TcpSocket,
    sync::mpsc::{Receiver, Sender},
    task::JoinHandle,
    time::sleep,
};

use super::worker::ConnectionWorker;

/// Connects to `server_address`, retrying every second, then exchanges messages through
/// `tx_incoming` and `rx_outgoing`.
pub struct NetworkClient<I, O> {
    /// The server's address.
    server_address: SocketAddr,
    /// The sender for messages received from the network to send to the application layer.
    tx_incoming: Sender<I>,
    /// The receiver for messages to send through the network.
    rx_outgoing: Receiver<O>,
}

impl<I, O> NetworkClient<I, O>
where
    I: Send + DeserializeOwned + 'static,
    O: Send + Serialize,
{
    /// Create a new client.
    pub fn new(
        server_address: SocketAddr,
        tx_incoming: Sender<I>,
        rx_outgoing: Receiver<O>,
    ) -> Self {
        Self {
            server_address,
            tx_incoming,
            rx_outgoing,
        }
    }

    /// Run the client.
    pub async fn run(self) -> io::Result<()> {
        tracing::info!("Trying to connect to server {}", self.server_address);

        let stream = loop {
            let socket = if self.server_address.is_ipv4() {
                TcpSocket::new_v4()?
            } else {
                TcpSocket::new_v6()?
            };

            match socket.connect(self.server_address).await {
                Ok(stream) => break stream,
                Err(e) => {
                    tracing::info!("Failed to connect to server (retrying): {e}");
                    sleep(Duration::from_secs(1)).await;
                }
            }
        };
        tracing::info!("Connected to {}", self.server_address);

        let worker = ConnectionWorker::new(stream, self.tx_incoming, self.rx_outgoing);
        worker.run().await;
        Ok(())
    }

    /// Spawn the client in a new task.
    pub fn spawn(self) -> JoinHandle<io::Result<()>>
    where
        I: 'static,
        O: 'static,
    {
        tokio::spawn(async move { self.run().await })
    }
}
