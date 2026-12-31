//! Aptos v1 source bindings. Algorithm bodies are generated from the pinned checkout.
//! Upstream names stay private to this module; DeterV exposes its own typed interface.
macro_rules! upstream {
    ($name:ident) => {
        // Keep upstream code and tests unchanged, including their lint conventions.
        #[allow(dead_code, clippy::all)]
        pub(super) mod $name {
            include!(concat!(env!("OUT_DIR"), "/", stringify!($name), ".rs"));
        }
    };
}

upstream!(scheduler);
upstream!(versioned_data);
upstream!(registered_dependencies);
upstream!(mutex);
upstream!(types);
upstream!(write_kind);

// Aptos's commit coordinator supplies exclusivity for this wrapper.
// Keep its unsafe implementation isolated; the adapter must obey that protocol.
#[allow(unsafe_code, dead_code, clippy::all, clippy::mut_from_ref)]
mod explicit_sync_wrapper {
    include!(concat!(env!("OUT_DIR"), "/explicit_sync_wrapper.rs"));
}

#[allow(dead_code)]
pub(super) mod block_executor {
    pub mod value {
        use super::super::write_kind::WriteOpKind;
        include!(concat!(env!("OUT_DIR"), "/value.rs"));
    }
}

pub(super) mod error {
    // DeterV has no VMStatus dependency. Preserve invariant failures as fatal messages.
    #[derive(Debug)]
    pub struct PanicError(pub String);

    impl std::fmt::Display for PanicError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(&self.0)
        }
    }
    impl std::error::Error for PanicError {}

    pub fn code_invariant_error(message: impl Into<String>) -> PanicError {
        PanicError(message.into())
    }
}
