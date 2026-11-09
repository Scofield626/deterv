//! Trusted wakeups: the Tokio notification used by `AuthorityCell`.
use super::authority_protocol::AuthorityProtocol;
use vstd::prelude::*;

verus! {

/// Evidence that a cell's permit was published and its own wakeup was signaled.
/// Only `Wakeup::signal` constructs a receipt, using that cell's publication token.
pub(crate) tracked struct Receipt {
    tracked published: AuthorityProtocol::published,
}

impl Receipt {
    pub closed spec fn inst_id(self) -> InstanceId {
        self.published.instance_id()
    }

    /// Borrow the publication token for a take that does not wait.
    pub proof fn published(tracked &self) -> (tracked published: &AuthorityProtocol::published)
        ensures
            published.instance_id() == self.inst_id(),
    {
        &self.published
    }
}

/// Tokio notification for one authority cell; it grants no authority.
#[verifier::external_body]
pub(super) struct Wakeup {
    notify: tokio::sync::Notify,
}

impl Wakeup {
    /// The authority-cell instance this wakeup serves.
    pub uninterp spec fn id(&self) -> InstanceId;

    /// Consuming the instance's only `wakeup_cap` gives each instance at most one `Wakeup`.
    #[verifier::external_body]
    pub(super) fn new(Tracked(cap): Tracked<AuthorityProtocol::wakeup_cap>) -> (wakeup: Self)
        ensures
            wakeup.id() == cap.instance_id(),
    {
        Self { notify: tokio::sync::Notify::new() }
    }

    /// Requiring the `published` token orders publication before the wake.
    #[verifier::external_body]
    pub(super) fn signal(
        &self,
        Tracked(published): Tracked<AuthorityProtocol::published>,
    ) -> (receipt: Tracked<Receipt>)
        requires
            published.instance_id() == self.id(),
        ensures
            receipt@.inst_id() == self.id(),
    {
        self.notify.notify_one();
        Tracked(Receipt { published })
    }

    /// Consumes the cell's one ticket and completes only after `signal`; this ordering is assumed.
    /// The returned token is a copy of the one passed to `signal`.
    #[verifier::external_body]
    pub(super) async fn wait(&self, ticket: Tracked<AuthorityProtocol::wait_ticket>) -> (published:
        Tracked<AuthorityProtocol::published>)
        requires
            ticket@.instance_id() == self.id(),
        ensures
            published@.instance_id() == self.id(),
    {
        self.notify.notified().await ;
        Tracked::assume_new()
    }
}

/// Reached only if a wakeup completes without publication; `wait`'s assumed ordering excludes it.
/// Panicking keeps such a wakeup from producing a permit.
#[verifier::external_body]
pub(super) fn lost_wakeup() -> !
    requires
        false,
{
    panic!("authority cell woke without publication")
}

} // verus!
