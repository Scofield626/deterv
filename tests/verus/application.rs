#[path = "../../framework/mod.rs"]
pub mod framework;

use framework::commit::CommittedEffects;
use framework::types::ObjId;
use vstd::prelude::*;

verus! {

// Equal keys and final values do not identify the exact ordered application.
pub fn release_duplicate_writes(
    committed: CommittedEffects<u64>,
    Ghost(store_id): Ghost<int>,
    Ghost(run_id): Ghost<int>,
    Ghost(task_id): Ghost<u64>,
    obj: ObjId,
)
    requires
        committed.matches(store_id, run_id, task_id, seq![(obj, 1u64), (obj, 2u64), (obj, 3u64)]),
{
    let ghost writes = seq![(obj, 1u64), (obj, 2u64), (obj, 3u64)];
    #[cfg(reject_foreign_store)]
    {
        let _ = committed.release(
            Ghost(store_id + 1),
            Ghost(run_id),
            Ghost(task_id),
            Ghost(writes),
        );
    }
    #[cfg(reject_reordered_writes)]
    {
        let ghost reordered = seq![(obj, 2u64), (obj, 1u64), (obj, 3u64)];
        let _ = committed.release(Ghost(store_id), Ghost(run_id), Ghost(task_id), Ghost(reordered));
    }
    #[cfg(not(any(reject_foreign_store, reject_reordered_writes)))]
    {
        let _ = committed.release(Ghost(store_id), Ghost(run_id), Ghost(task_id), Ghost(writes));
        #[cfg(reject_reused_application)]
        {
            let _ = committed.release(
                Ghost(store_id),
                Ghost(run_id),
                Ghost(task_id),
                Ghost(writes),
            );
        }
    }
}

// Empty-access tasks still belong to one run and require their own application.
pub fn release_empty_application(
    committed: CommittedEffects<u64>,
    Ghost(store_id): Ghost<int>,
    Ghost(run_id): Ghost<int>,
    Ghost(task_id): Ghost<u64>,
)
    requires
        committed.matches(store_id, run_id, task_id, Seq::empty()),
{
    let ghost writes = Seq::<(ObjId, u64)>::empty();
    #[cfg(reject_foreign_run)]
    {
        let _ = committed.release(
            Ghost(store_id),
            Ghost(run_id + 1),
            Ghost(task_id),
            Ghost(writes),
        );
    }
    #[cfg(not(reject_foreign_run))]
    {
        let _ = committed.release(Ghost(store_id), Ghost(run_id), Ghost(task_id), Ghost(writes));
    }
}

} // verus!
