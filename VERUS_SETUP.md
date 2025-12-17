# Verus Setup Guide

This guide explains how to set up Verus for formal verification of the VDC implementation.

## Prerequisites

- Rust toolchain (rustup)
- Git
- Z3 SMT solver (will be installed by Verus)

## Installation Steps

### 1. Clone Verus Repository

```bash
git clone https://github.com/verus-lang/verus.git
cd verus
```

### 2. Build Verus

Follow the instructions in the Verus repository:

```bash
# Install dependencies
./tools/get-z3.sh  # Downloads Z3 SMT solver

# Build Verus
cargo build --release
```

### 3. Add Verus to PATH

```bash
export PATH="$PATH:/path/to/verus/source/target-verus/release"
```

Or add to your shell profile (~/.bashrc, ~/.zshrc, etc.):
```bash
export VERUS_HOME=/path/to/verus
export PATH="$PATH:$VERUS_HOME/source/target-verus/release"
```

## Integrating Verus with verified-vdc

### Option 1: Using Verus Directly

To verify Rust files with Verus specifications:

```bash
verus path/to/verified-vdc/src/lib.rs
```

### Option 2: Configure Cargo Dependencies

Update `Cargo.toml` to use local Verus dependencies:

```toml
[dependencies]
vstd = { path = "../verus/source/vstd", optional = true }
builtin = { path = "../verus/source/builtin", optional = true }
builtin_macros = { path = "../verus/source/builtin_macros", optional = true }

[features]
verus = ["vstd", "builtin", "builtin_macros"]

[package.metadata.verus]
verify = true
```

Then you can use:
```bash
cargo verus verify
```

## Converting the Current Implementation to Full Verus

The current implementation includes formal specifications as comments. To enable actual Verus verification:

### 1. Add Verus Imports

Replace the current imports with:
```rust
use builtin::*;
use builtin_macros::*;
use vstd::prelude::*;
```

### 2. Wrap Code in `verus!` Block

```rust
verus! {
    // Your verified code here
}
```

### 3. Convert Specifications

Convert comment-based specifications to actual Verus annotations:

```rust
// Before (comment):
// requires: !obj_versions.is_empty()
// ensures: result > all versions

// After (Verus):
pub fn calculate_next_version(obj_versions: Vec<(ObjectID, SequenceNumber)>) -> (result: SequenceNumber)
    requires
        obj_versions.len() > 0,
    ensures
        forall|i: int| 0 <= i < obj_versions.len() ==> result > obj_versions[i].1,
{
    // implementation
}
```

### 4. Add Proof Functions

Implement proof functions for lemmas:

```rust
proof fn lemma_next_version_greater(obj_versions: Seq<(ObjectID, SequenceNumber)>, i: int)
    requires
        obj_versions.len() > 0,
        0 <= i < obj_versions.len(),
    ensures
        calculate_next_version(obj_versions) > obj_versions[i].1,
{
    // Proof body - guides the SMT solver
    lemma_max_seq_num_is_maximum(obj_versions, i);
}
```

## Example: Verified calculate_next_version

Here's how the `calculate_next_version` function would look with full Verus verification:

```rust
verus! {

pub open spec fn max_seq_num(obj_versions: Seq<(ObjectID, SequenceNumber)>) -> SequenceNumber
    recommends obj_versions.len() > 0
    decreases obj_versions.len()
{
    if obj_versions.len() == 1 {
        obj_versions[0].1
    } else {
        let rest_max = max_seq_num(obj_versions.drop_last());
        let last = obj_versions.last().1;
        if rest_max > last { rest_max } else { last }
    }
}

pub fn calculate_next_version(obj_versions: &Vec<(ObjectID, SequenceNumber)>) -> (result: SequenceNumber)
    requires
        obj_versions.len() > 0,
    ensures
        forall|i: int| 0 <= i < obj_versions.len() ==> result > obj_versions@[i].1,
        result == max_seq_num(obj_versions@) + 1,
{
    let max_seq = obj_versions.iter()
        .map(|(_, seq_num)| *seq_num)
        .max()
        .expect("obj_versions is not empty");
    
    proof {
        // Prove that max_seq equals spec's max_seq_num
        lemma_max_seq_num_correct(obj_versions@);
    }
    
    max_seq + 1
}

proof fn lemma_max_seq_num_correct(obj_versions: Seq<(ObjectID, SequenceNumber)>)
    requires
        obj_versions.len() > 0,
    ensures
        forall|i: int| 0 <= i < obj_versions.len() ==> 
            max_seq_num(obj_versions) >= obj_versions[i].1,
    decreases obj_versions.len()
{
    if obj_versions.len() == 1 {
        // Base case: trivially true
    } else {
        // Inductive case
        lemma_max_seq_num_correct(obj_versions.drop_last());
    }
}

} // verus!
```

## Running Verification

Once you've converted the code:

```bash
# Verify a single file
verus src/lib.rs

# Or using cargo-verus
cargo verus verify

# With verbose output
verus --verbose src/lib.rs

# To see detailed SMT queries
verus --log-all src/lib.rs
```

## Troubleshooting

### "Cannot find Z3"
- Run `./tools/get-z3.sh` in the Verus directory
- Ensure Z3 is in your PATH

### "Verification failed"
- Check that all preconditions are satisfied
- Add intermediate assertions to guide the prover
- Use `assert(...) by { /* proof hints */ }` for complex proofs

### "Timeout"
- Increase timeout: `verus --rlimit 1000000 src/lib.rs`
- Simplify specifications or break into smaller lemmas

## Resources

- [Verus Guide](https://verus-lang.github.io/verus/guide/)
- [Verus Tutorial](https://github.com/verus-lang/verus/tree/main/source/docs)
- [Verus Examples](https://github.com/verus-lang/verus/tree/main/examples)
- [Verus Discord](https://discord.gg/verus)

## Next Steps

1. Set up Verus following the steps above
2. Convert specifications from comments to Verus annotations
3. Add proof functions for lemmas
4. Run verification and fix any issues
5. Document verification results

The current implementation provides a solid foundation with all the necessary specifications as comments, making conversion to full Verus straightforward.
