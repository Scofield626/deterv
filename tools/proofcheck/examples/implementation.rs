use vstd::prelude::*;

verus! {

pub fn increment(input: u64) -> (result: u64)
    requires
        input < u64::MAX,
    ensures
        result == input + 1,
{
    input + 1
}

} // verus!
