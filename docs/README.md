# Verified-VDC Documentation Index

**Last Updated**: 2026-02-03

This directory contains comprehensive documentation for the Verified-VDC project following spec-driven development methodology.

---

## Core Documentation

### 📋 [Engineering Plan](engineering_plan.md)
**Purpose**: Detailed project plan with unfinished jobs, timeline, and risk assessment

**Contents**:
- Current state assessment (912 LOC, 10 admitted proofs)
- Phase 1 unfinished jobs inventory (8 priority tasks)
- Phase 2 roadmap (refinement extension)
- Timeline estimates (2-3 weeks for Phase 1)
- Risk mitigation strategies

**Audience**: Project managers, contributors

---

### 🏗️ [Design Document](design.md)
**Purpose**: System architecture, algorithms, and proof strategy

**Contents**:
- Component architecture and abstraction layers
- Core algorithm: `get_prior_dependency_and_update`
- Concurrency model (linearizability, async coordination)
- Proof architecture and dependency graph
- Phase 1 vs Phase 2 scope comparison
- Design decisions and rationales

**Audience**: Verification engineers, researchers

---

### 🔬 [Methodology](methodology.md)
**Purpose**: Spec-driven development workflow and proof engineering techniques

**Contents**:
- 5-phase development workflow (Spec → Properties → Proofs → Verification → Documentation)
- Proof engineering patterns (induction, triggers, composition)
- Common pitfalls and solutions
- Tools and commands
- Example: Adding a new property

**Audience**: Contributors, proof engineers

---

## Quick Start

### For New Contributors
1. Read [Methodology](methodology.md) to understand the workflow
2. Review [Design Document](design.md) for system architecture
3. Check [Engineering Plan](engineering_plan.md) for current tasks
4. Pick a task from the unfinished jobs list

### For Researchers
1. Read [Design Document](design.md) for verification approach
2. Review proof architecture and admitted proofs
3. See Phase 2 roadmap for refinement extension

### For Project Managers
1. Check [Engineering Plan](engineering_plan.md) for timeline
2. Review progress tracking and metrics
3. Monitor risk assessment

---

## Document Relationships

```mermaid
graph TD
    A[Methodology] -->|Defines workflow| B[Engineering Plan]
    A -->|Guides development| C[Design Document]
    B -->|Implements| C
    C -->|Specifies| D[Source Code]
    B -->|Tracks| E[Task.md]
    E -->|Updates| B
```

---

## Additional Resources

### External Documentation
- **Verus Guide**: https://verus-lang.github.io/verus/guide/
- **vstd API**: https://verus-lang.github.io/verus/verusdoc/vstd/
- **Project README**: `../README.md`

### Future Documentation (TODO)
- [ ] `integration_contract.md` - Integration assumptions and contracts
- [ ] `proof_patterns.md` - Reusable proof templates
- [ ] `verification_results.md` - Detailed verification metrics
- [ ] `phase2_plan.md` - Detailed Phase 2 implementation plan

---

## Maintenance

### Updating Documentation
- **After completing a task**: Update engineering_plan.md progress
- **After proving a lemma**: Update design.md proof status
- **After changing workflow**: Update methodology.md
- **After major milestones**: Update this README

### Documentation Standards
- Use GitHub-flavored Markdown
- Include mermaid diagrams for architecture
- Keep examples concise and runnable
- Update "Last Updated" dates
- Cross-reference related documents

---

## Version History

| Version | Date | Changes |
|---------|------|---------|
| 1.0 | 2026-02-03 | Initial documentation structure created |

---

## Contact

For questions or suggestions about documentation:
- Open an issue in the repository
- Refer to the main project README for contact information
