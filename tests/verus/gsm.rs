#[path = "../../framework/mod.rs"]
pub mod framework;

use framework::commit::commit_effect_ghost;
use framework::gsm;
use framework::permissions::init_obj_invariant;
use framework::spec::versions::advance_head;
use framework::types::*;
use vstd::prelude::*;

verus! {

/// Runtime token transitions compose without opening both invariants together.
pub fn two_object_projection() {
    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let tracked (ix, px) = init_obj_invariant(x, SeqNum { value: INITIAL_VERSION }, 1);
    let tracked (iy, py) = init_obj_invariant(y, SeqNum { value: INITIAL_VERSION }, 2);
    let ghost initial = IMap::empty().insert(x, px.state()).insert(y, py.state());
    proof {
        assert(gsm::init(initial));
        gsm::lemma_init(initial);
    }
    let Tracked(py) = commit_effect_ghost(Tracked(&iy), Tracked(py));
    let ghost middle = initial.insert(y, py.state());
    proof {
        assert(middle.dom() =~= initial.dom());
        assert(initial.contains_key(y));
        assert(gsm::next(initial, middle, y));
        gsm::lemma_next(initial, middle, y);
        assert(!gsm::head(middle).contains_key(x));
        assert(gsm::head(middle)[y].value == INITIAL_VERSION + 1);
    }
    let Tracked(px) = commit_effect_ghost(Tracked(&ix), Tracked(px));
    proof {
        let final_objects = middle.insert(x, px.state());
        assert(final_objects.dom() =~= middle.dom());
        assert(middle[x] == initial[x]);
        assert(gsm::next(middle, final_objects, x));
        gsm::lemma_next(middle, final_objects, x);
        assert(gsm::head(final_objects) =~= advance_head(
            IMap::empty(),
            ISet::empty().insert(x).insert(y),
        ));
    }
}

pub fn authority_and_version_contract() {
    let obj = ObjId { id: 1 };
    let tracked (inv, permit) = init_obj_invariant(obj, SeqNum { value: INITIAL_VERSION }, 1);
    #[cfg(reject_foreign_authority)]
    {
        let tracked (other, foreign) = init_obj_invariant(
            obj,
            SeqNum { value: INITIAL_VERSION },
            2,
        );
        let _ = commit_effect_ghost(Tracked(&inv), Tracked(foreign));
    }
    let Tracked(advanced) = commit_effect_ghost(Tracked(&inv), Tracked(permit));
    proof {
        #[cfg(reject_version_jump)]
        assert(advanced.version().value == INITIAL_VERSION + 2);
    }
    #[cfg(reject_reused_permit)]
    let _ = commit_effect_ghost(Tracked(&inv), Tracked(permit));
}

#[cfg(reject_overflow)]
pub fn overflow() {
    let tracked (inv, permit) = init_obj_invariant(
        ObjId { id: 1 },
        SeqNum { value: MAX_VERSION },
        1,
    );
    let _ = commit_effect_ghost(Tracked(&inv), Tracked(permit));
}

} // verus!
