//! Pessimistic scheduling with a notification for each object version.
pub mod task;
pub mod vdc;

pub use task::spawn_task;
pub use vdc::VersionedDependencyController;
