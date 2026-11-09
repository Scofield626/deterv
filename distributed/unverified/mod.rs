//! Remora's stateful execution path, ported to deterv's types and per-object versions (an input
//! accessed at v is written at v + 1), with two changes:
//! - A proxy reads each input's value and version once and runs the task on the values it checked.
//! - A proxy sends no result for a transaction whose input versions differ from the assigned ones.
pub mod api;
pub mod networking;
pub mod primary;
pub mod proxy;
pub mod versioned_dependency_controller;

/// Default channel size for communication between components.
pub const DEFAULT_CHANNEL_SIZE: usize = 100_000;

/// Return a socket address on the local machine with a random port.
#[cfg(test)]
fn get_test_address() -> std::net::SocketAddr {
    std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
}
