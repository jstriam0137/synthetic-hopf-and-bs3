# Uniform synthetic Hopf fibrations

The ordinary Coq-HoTT and safe Cubical Agda libraries each construct four H-spaces and their Hopf fibrations using a single finite multiplication factory and a common Hopf assembly. The normalization supplies a unit, both unit homotopies and their agreement at the unit.

| Case | H-space and model fibre | Projection | Ordinary Rocq | Cubical Agda |
|---|---|---|---|---|
| Real | S⁰ | S¹ → S¹ | [real_hspace and real_projection](ordinary/rocq/project/Spheres/Hopf.v#L60) | [Real](cubical/agda/src/Hopf/Spheres/Real.agda) |
| Complex | S¹ | S³ → S² | [complex_hspace and complex_projection](ordinary/rocq/project/Spheres/Hopf.v#L63) | [Complex](cubical/agda/src/Hopf/Spheres/Complex.agda) |
| Quaternionic | S³ | S⁷ → S⁴ | [quaternionic_hspace and quaternionic_projection](ordinary/rocq/project/Spheres/Hopf.v#L66) | [Quaternionic](cubical/agda/src/Hopf/Spheres/Quaternionic.agda) |
| Octonionic | S⁷ | S¹⁵ → S⁸ | [octonionic_hspace and octonionic_projection](ordinary/rocq/project/Spheres/Hopf.v#L69) | [Octonionic](../shared/src/Hopf/Spheres/Octonionic.agda) |

Each declared projection is the family projection in the specified sphere coordinates. Its homotopy fibre is equivalent to the family fibre at every point. The poles have chosen equivalences with the model sphere. Globally the equivalence with that sphere is propositionally truncated. The real case uses explicit division on both poles. [Rocq producer trace](ordinary/rocq/PRODUCERS.md) · [Cubical producer trace](cubical/agda/AGDA-PRODUCERS.md) · [Full Rocq types](ordinary/rocq/client/HopfSpheresClient.v) · [Full Cubical types and clients](cubical/agda/client/Hopf/Tests/Spheres/HopfSpheresClient.agda)

## Reproduction

For Agda in this optimization checkout, use the [bounded checker](../../OPTIMIZATION.md), which includes the [shared Hopf package](../shared/README.md). The original Agda release commands below require the frozen archive and its source hashes.

From this directory on Linux or WSL, run the command for the installed pinned toolchain.

~~~sh
ROCQ=/path/to/pinned/rocq python3 BUILD.py rocq
AGDA=/path/to/pinned/agda python3 BUILD.py agda
~~~

Each build starts with sources and writes its proof objects and logs to a fresh directory. The Rocq command includes the external client and recursive kernel verification. The Agda command includes all five clients and the full compiler dependency graph check. To include the original Rocq manuscript interfaces on the same clock, use `ROCQ=/path/to/pinned/rocq python3 BUILD.py rocq-with-manuscript`. [Rocq toolchain pins](ordinary/rocq/toolchain-pins.json) · [Agda compiler, dependency and builtin hashes](cubical/agda/manifest.json)

## Clean laptop results

| Scope | Baseline seconds | Optimized seconds | Reduction |
|---|---:|---:|---:|
| Ordinary Rocq core | 2,508.143 | 1,000.407 | 60.11% |
| Cubical Agda core | 4,808.797 | 2,007.681 | 58.25% |

The continuous Rocq build including the original manuscript took 1,465.163 seconds. Toolchain installation is excluded. Both libraries rebuild the retained proof dependencies from source. The receipts give the measured aggregate process-tree memory, CPU time, swap counters, exact commands, build order, hashes and logs. [Rocq comparison](ordinary/evidence/core-comparison.json) · [Rocq core receipt](ordinary/evidence/core-evidence/receipt.json) · [Rocq manuscript run](ordinary/evidence/retained-receipt.json) · [Agda comparison and Windows host memory](cubical/optimization-evidence/optimization-audit.json) · [Agda receipt](cubical/optimization-evidence/receipt.json)

The optimized ordinary core has 375 recursively verified modules. The original manuscript brings the count to 401. The documentation copied from the original release includes its historical module counts. The Agda core has 782 freshly checked sources. [Ordinary source manifest](ordinary/rocq/proofs.json) · [Cubical per-module inventory](cubical/agda/evidence/inventory.json)

The foundational audit identifies the primitive declarations and their roles. The trusted base includes the pinned checkers, implementations of the permitted foundational primitives and the host used for the measurements. [Ordinary foundations](ordinary/docs/FOUNDATIONS.md) · [Cubical foundations](cubical/docs/FOUNDATIONS.md) · [Ordinary license and notices](ordinary/THIRD-PARTY-NOTICES.md) · [Cubical license and notices](cubical/THIRD-PARTY-NOTICES.md)
