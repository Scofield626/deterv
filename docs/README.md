# Verified-VDC Documentation Index

**Last Updated**: 2026-02-06\
**Status**: ✅ Phase 1 + Phase 2 Complete

This directory contains comprehensive documentation for the Verified-VDC project following spec-driven development methodology.

______________________________________________________________________

## Project Status

### Phase 2 Verification ✅ Complete

```text
verification results:: 85 verified, 0 errors
```

| Metric | Value |
|--------|-------|
| Proof Bodies | Mechanized (no `assume`) |
| Verification Status | 85 verified, 0 errors |
| Phase Status | Phase 1 + Phase 2 complete |

______________________________________________________________________

## Core Documentation

### 📋 [Engineering Plan](engineering_plan.md)

**Purpose**: Detailed project plan with progress tracking, proof inventory, and follow-on roadmap

**Contents**:

- ✅ Phase 1 completion summary
- ✅ Phase 2 completion summary
- Proof inventory and validation results
- Follow-on roadmap (post-Phase 2)
- Risk assessment (updated)

**Audience**: Project managers, contributors

______________________________________________________________________

### 🏗️ [Design Document](design.md)

**Purpose**: System architecture, algorithms, and proof strategy

**Contents**:

- Component architecture and abstraction layers
- Core algorithm: `get_prior_dependency_and_update`
- Concurrency model (linearizability, async coordination)
- Proof architecture and dependency graph
- Phase 1 + Phase 2 scope comparison

**Audience**: Verification engineers, researchers

______________________________________________________________________

### 🔬 [Methodology](methodology.md)

**Purpose**: Spec-driven development workflow and proof engineering techniques

**Contents**:

- 5-phase development workflow
- Proof engineering patterns (induction, triggers, composition)
- Common pitfalls and solutions
- Tools and commands

**Audience**: Contributors, proof engineers

______________________________________________________________________

### 🔁 [VerusSync Migration Plan](verus_sync_migration_plan.md)

**Purpose**: Plan for migrating from pure spec verification to executable protocol verification using VerusSync

**Contents**:

- Phased migration scope and trusted boundary
- Proposed `sync/` module architecture and code skeletons
- Proof TODO checklists by phase
- Risks, mitigations, and milestone acceptance criteria

**Audience**: Verification engineers implementing executable concurrency proofs

______________________________________________________________________

## Quick Start

### Running Verification

```bash
cd /home/ubuntu/verified-vdc
verus --crate-type lib mod.rs
```

### For New Contributors

1. Read [Methodology](methodology.md) to understand the workflow
1. Review [Design Document](design.md) for system architecture
1. Check [Engineering Plan](engineering_plan.md) for follow-on tasks
1. Use [VerusSync Migration Plan](verus_sync_migration_plan.md) for executable-verification work

### For Researchers

1. Read [Design Document](design.md) for verification approach
1. Review proven lemmas in `get_prior_deps.rs`
1. See refinement proofs and results in the Engineering Plan

______________________________________________________________________

## Document Relationships

```mermaid
graph TD
    A[Methodology] -->|Defines workflow| B[Engineering Plan]
    A -->|Guides development| C[Design Document]
    B -->|Implements| C
    C -->|Specifies| D[Source Code]
```

______________________________________________________________________

## Additional Resources

### External Documentation

- **Verus Guide**: <https://verus-lang.github.io/verus/guide/>
- **vstd API**: <https://verus-lang.github.io/verus/verusdoc/vstd/>
- **Project README**: `../README.md`

### Future Documentation (Post-Phase 2)

- [ ] `integration_contract.md` - Integration assumptions and contracts
- [ ] `refinement_spec.md` - Sequential model specification

______________________________________________________________________

## Version History

| Version | Date | Changes |
|---------|------|---------|
| 1.4 | 2026-02-06 | Add VerusSync migration plan to documentation index |
| 1.3 | 2026-02-05 | Align docs with Phase 2 completion |
| 1.2 | 2026-02-04 | Document committed_versions_for_object set-comprehension definition |
| 1.1 | 2026-02-03 | Phase 1 completion update |
| 1.0 | 2026-02-03 | Initial documentation structure |

______________________________________________________________________

## Contact

For questions or suggestions about documentation:

- Open an issue in the repository
- Refer to the main project README for contact information
