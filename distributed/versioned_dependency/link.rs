//! Trusted link between two nodes: a channel whose messages can carry tracked payloads.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use vstd::prelude::*;

verus! {

/// A channel between two nodes.
/// A received message was sent, and a sent message is received at most once.
/// Messages can be delayed and reordered, and neither node crashes.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Link<T> {
    sender: crossbeam_channel::Sender<T>,
    receiver: crossbeam_channel::Receiver<T>,
}

impl<T> Link<T> {
    /// What every message on this link satisfies.
    pub uninterp spec fn predicate(&self, message: T) -> bool;

    #[verifier::external_body]
    pub fn new(Ghost(predicate): Ghost<spec_fn(T) -> bool>) -> (link: Self)
        ensures
            forall|message: T| #[trigger] link.predicate(message) == predicate(message),
    {
        let (sender, receiver) = crossbeam_channel::unbounded();
        Self { sender, receiver }
    }

    /// The sender gives up the message, with every tracked value in it.
    #[verifier::external_body]
    pub fn send(&self, message: T)
        requires
            self.predicate(message),
    {
        let _ = self.sender.send(message);
    }

    /// Block until a sent message arrives; no other receive returns it.
    #[verifier::external_body]
    pub fn receive(&self) -> (message: T)
        ensures
            self.predicate(message),
    {
        self.receiver.recv().expect("a link holds its own sender")
    }
}

} // verus!
