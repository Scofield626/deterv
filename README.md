# verified-vdc

Verified implementation of Versioned Dependency Controller (VDC)

## Overview

This repository provides a formally specified implementation of the Versioned Dependency Controller, originally developed for the Sui blockchain's Remora executor. The VDC is responsible for dynamically maintaining inter-task dependency graphs when tasks access overlapping resources at different versions.

## Original Implementation

The original VDC implementation can be found at: https://github.com/Scofield626/sui/blob/simple-checkpoint/crates/remora/src/executor/versioned_dependency_controller.rs

## Key Features

- **Concurrent dependency tracking**: Manages dependencies between tasks accessing versioned objects
- **Version-based synchronization**: Tracks object access at specific version numbers
- **Formal specifications**: Includes detailed pre/post-conditions and invariants suitable for formal verification
- **Comprehensive test suite**: Validates all major behaviors including edge cases

## Core Concepts

### Versioned Dependencies

The VDC tracks dependencies based on `(ObjectID, SequenceNumber)` pairs. When a task accesses objects at specific versions:

1. **Prior dependencies**: Tasks wait on notifications from previous tasks that accessed the same object versions
2. **Next dependencies**: Tasks register notifications for future tasks that will access the next version

### Key Operations

- `get_prior_dependency_and_update`: Returns handles to wait on (prior) and handles to notify (next) for a set of versioned objects
- `remove_dependency`: Cleans up dependency tracking for completed tasks
- `calculate_next_version`: Computes the next version number as max(current_versions) + 1

## Formal Specifications

The implementation includes detailed formal specifications as comments, written in a style compatible with the Verus verification framework:

### Invariants

- `inv_initial_version`: The initial version is always 2
- `inv_valid_entries`: All map entries contain valid task handles

### Properties

- `calculate_next_version` always returns a value strictly greater than all input versions
- Operations preserve the `initial_version` invariant
- Dependencies are properly ordered to prevent deadlocks

## Building and Testing

```bash
# Build the project
cargo build

# Run all tests
cargo test

# Run with verbose output
cargo test -- --nocapture
```

## Test Coverage

The test suite validates:
- Basic controller creation and initialization
- Dependency tracking with single and multiple objects
- Version number calculations
- Prior and next dependency handling
- Edge cases with initial version behavior
- Ignore flags for selective dependency tracking
- Dependency removal and cleanup

## License

Copyright (c) Mysten Labs, Inc.
SPDX-License-Identifier: Apache-2.0