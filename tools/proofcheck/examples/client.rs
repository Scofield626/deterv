mod implementation;
use implementation::increment;
use vstd::prelude::*;

verus! {

pub fn client(input: u64)
    requires
        input < u64::MAX,
{
    let result = increment(input);
    assert(result == input + 1);
}

} // verus!
