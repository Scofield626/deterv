//! Remora's stateful execution path, ported to deterv's types and per-object versions (an input
//! accessed at v is written at v + 1), with three changes:
//! - A proxy reads each input's value and version once and runs the task on the values it checked.
//! - A proxy sends no result for a transaction whose input versions differ from the assigned ones.
//! - Dialed connections also set `TCP_NODELAY`, and a connection's writer yields once before each
//!   write so that messages queued meanwhile share the syscall.
use std::net::{Ipv4Addr, SocketAddr};

pub mod api;
pub mod networking;
pub mod primary;
pub mod proxy;
pub mod versioned_dependency_controller;

/// Default channel size for communication between components.
pub const DEFAULT_CHANNEL_SIZE: usize = 100_000;

pub struct ProxyInfo {
    /// The listening address for the proxy's P2P network.
    pub listen_proxy_address: SocketAddr,
    /// The listening address for the primary connection.
    pub listen_primary_address: SocketAddr,
}

pub struct ValidatorConfig {
    /// The address of the primary server where the clients connect.
    pub client_server_address: SocketAddr,
    /// Each proxy's addresses, indexed by proxy id.
    pub proxies: Vec<ProxyInfo>,
}

/// Listen on every interface at the port of `address`.
fn listen_address(address: SocketAddr) -> SocketAddr {
    (Ipv4Addr::UNSPECIFIED, address.port()).into()
}

/// Return a socket address on the local machine with a random port.
#[cfg(test)]
fn get_test_address() -> SocketAddr {
    std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
}
