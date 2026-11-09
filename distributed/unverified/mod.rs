//! Remora's stateful execution path, ported to deterv's types.
pub mod networking;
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
