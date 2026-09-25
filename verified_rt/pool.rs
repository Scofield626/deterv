// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Fixed-size thread pool for `verified_rt` task scheduling.
//!
//! Replaces per-task `vstd::thread::spawn` with a pre-spawned pool of worker
//! threads sharing an MPSC work queue.
//!
//! # Why this can't be pure vstd
//!
//! A thread pool requires sending new work to already-running threads.
//! vstd provides `vstd::thread::spawn` (closure fixed at spawn time) and
//! atomics, but no channels, `Mutex`, `Condvar`, or `UnsafeCell` — and
//! `unsafe impl Send/Sync` is forbidden in Verus.  There is no way to
//! build a shared mutable work queue in pure vstd.
//!
//! # Trust surface (minimized)
//!
//! | Item                | Kind            | Why external                       |
//! |---------------------|-----------------|------------------------------------|
//! | `TrustedPool` struct | `external_body` | Contains `crossbeam` sender + workers |
//! | `PoolHandle` struct | `external_body` | Contains `crossbeam` receiver      |
//! | `impl TrustedPool`  | `external`      | Channel send, thread spawn/join    |
//! | `impl PoolHandle`   | `external`      | Channel recv                       |
//!
//! `crossbeam-channel` (MPMC) and `std::thread` are trusted. The MPMC channel
//! eliminates the `Mutex` wrapper that `std::sync::mpsc` required for shared
//! receive access among worker threads.
use std::result::Result;
use std::thread::{self, JoinHandle};
use std::vec::Vec;

use vstd::prelude::*;

verus! {

/// Fixed-size thread pool with a shared MPMC work queue (`crossbeam-channel`).
#[verifier::external_body]
pub struct TrustedPool {
    sender: crossbeam_channel::Sender<Box<dyn FnOnce() + Send + 'static>>,
    workers: Vec<JoinHandle<()>>,
}

/// Joinable handle for a pool-submitted task.  Uses a one-shot `crossbeam`
/// bounded(1) channel for result delivery.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct PoolHandle<T> {
    rx: crossbeam_channel::Receiver<Result<T, String>>,
}

impl<T> PoolHandle<T> {
    pub uninterp spec fn predicate(&self, value: T) -> bool;
}

pub assume_specification<F, T>[ TrustedPool::submit ](pool: &TrustedPool, f: F) -> (handle:
    PoolHandle<T>) where F: FnOnce() -> T + Send + 'static, T: Send + 'static
    requires
        f.requires(()),
    ensures
        forall|value: T| #[trigger] handle.predicate(value) ==> f.ensures((), value),
;

pub assume_specification<F>[ TrustedPool::submit_detached ](pool: &TrustedPool, f: F) where
    F: FnOnce() + Send + 'static,

    requires
        f.requires(()),
;

pub assume_specification<T>[ PoolHandle::<T>::join ](handle: PoolHandle<T>) -> (result: Result<
    T,
    String,
>)
    ensures
        match result {
            Ok(value) => handle.predicate(value),
            Err(_) => true,
        },
;

} // verus!
type BoxedTask = Box<dyn FnOnce() + Send + 'static>;

#[verifier::external]
impl TrustedPool {
    pub fn new(num_threads: usize) -> Self {
        assert!(
            num_threads > 0,
            "TrustedPool requires at least one worker thread"
        );
        let (sender, receiver) = crossbeam_channel::unbounded::<BoxedTask>();

        let mut workers = Vec::with_capacity(num_threads);
        for _ in 0..num_threads {
            let rx = receiver.clone();
            workers.push(thread::spawn(move || loop {
                match rx.recv() {
                    Ok(f) => f(),
                    Err(_) => break,
                }
            }));
        }

        TrustedPool { sender, workers }
    }

    pub fn submit<F, T>(&self, f: F) -> PoolHandle<T>
    where
        F: FnOnce() -> T + Send + 'static,
        T: Send + 'static,
    {
        let (tx, rx) = crossbeam_channel::bounded(1);

        let boxed: BoxedTask = Box::new(move || {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
            let _ = tx.send(result.map_err(|e| {
                if let Some(s) = e.downcast_ref::<&str>() {
                    s.to_string()
                } else if let Some(s) = e.downcast_ref::<String>() {
                    s.clone()
                } else {
                    "unknown panic".to_string()
                }
            }));
        });

        self.sender.send(boxed).expect("pool not shut down");
        PoolHandle { rx }
    }

    pub fn submit_detached<F>(&self, f: F)
    where
        F: FnOnce() + Send + 'static,
    {
        let boxed: BoxedTask = Box::new(f);
        self.sender.send(boxed).expect("pool not shut down");
    }

    pub fn shutdown(self) {
        drop(self.sender);
        for w in self.workers {
            let _ = w.join();
        }
    }
}

#[verifier::external]
impl<T> PoolHandle<T> {
    pub fn join(self) -> Result<T, String> {
        self.rx
            .recv()
            .expect("worker dropped sender without sending result")
    }
}
