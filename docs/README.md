# Verified-VDC Documentation Index

**Last Updated**: 2026-02-04\
**Status**: ✅ Phase 1 Complete

This directory contains comprehensive documentation for the Verified-VDC project following spec-driven development methodology.

______________________________________________________________________

## Project Status

### Phase 1 Verification ✅ Complete

```text
verification results:: 33 verified, 0 errors
```

| Metric | Value |
|--------|-------|
| Proven Lemmas | 8 induction-based proofs |
| Documented Axioms | 2 (vstd internals + Map/Set) |
| Verification Status | 33 verified, 0 errors |

______________________________________________________________________

## Core Documentation

### 📋 [Engineering Plan](engineering_plan.md)

**Purpose**: Detailed project plan with progress tracking and Phase 2 roadmap

**Contents**:

- ✅ Phase 1 completion summary
- Proven lemmas inventory (8 proofs)
- Documented axioms with soundness justification
- Phase 2 roadmap (refinement extension)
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
- Phase 1 vs Phase 2 scope comparison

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

## Quick Start

### Running Verification

```bash
cd /home/ubuntu/verified-vdc
verus --crate-type lib mod.rs
```

### For New Contributors

1. Read [Methodology](methodology.md) to understand the workflow
1. Review [Design Document](design.md) for system architecture
1. Check [Engineering Plan](engineering_plan.md) for Phase 2 tasks

### For Researchers

1. Read [Design Document](design.md) for verification approach
1. Review proven lemmas in `get_prior_deps.rs`
1. See Phase 2 roadmap for refinement extension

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
| 1.2 | 2026-02-04 | Document committed_versions_for_object set-comprehension definition |
| 1.1 | 2026-02-03 | Phase 1 completion update |
| 1.0 | 2026-02-03 | Initial documentation structure |

______________________________________________________________________

## Contact

For questions or suggestions about documentation:

- Open an issue in the repository
- Refer to the main project README for contact information
