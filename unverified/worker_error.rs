use std::any::Any;
use std::error::Error;
use std::fmt::{Debug, Display, Formatter, Result as FmtResult};
use std::sync::Mutex;

/// A callback panicked on a runtime-owned worker.
pub struct WorkerError {
    // Preserve the panic payload and keep errors shareable across threads.
    panic: Mutex<Box<dyn Any + Send>>,
}

impl WorkerError {
    pub(crate) fn from_panic(panic: Box<dyn Any + Send>) -> Self {
        Self {
            panic: Mutex::new(panic),
        }
    }
}

impl Debug for WorkerError {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.debug_tuple("WorkerError")
            .field(&format_args!("{self}"))
            .finish()
    }
}

impl Display for WorkerError {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        let panic = self.panic.lock().unwrap_or_else(|error| error.into_inner());
        let message = if let Some(message) = panic.downcast_ref::<String>() {
            message.as_str()
        } else if let Some(message) = panic.downcast_ref::<&str>() {
            message
        } else {
            "non-string panic payload"
        };
        write!(f, "worker panicked: {message}")
    }
}

impl Error for WorkerError {}
