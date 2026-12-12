# Library migration status

Updated 20 November 2026. The reorganized library passed its own fresh acceptance
checks. The mathematical construction is unchanged. For the current build commands see
the [optimization guide](../../../OPTIMIZATION.md).

| Component | Status | Evidence |
|---|---|---|
| Frozen uniform Rocq core, all four algebras | Checked, including recursive kernel validation | `frozen/ordinary-rocq-four-structural-with-evidence.tar.gz` |
| Frozen uniform Cubical Agda core, all four algebras | Checked from source | `frozen/cubical-agda-four-with-evidence.tar.gz` |
| Frozen Rocq manuscript supplements | Checked in the background repeat | `frozen/ordinary-rocq-four-and-manuscript-source-and-evidence.tar.gz` |
| Renamed Rocq core | Checked; timing acceptance passed | `validation/rocq-names-20261120T200211Z/` |
| Renamed Cubical Agda core | Checked; timing acceptance passed | `validation/agda-names-20261120T203654Z/` |
| Glossary, source maps, foundations, exposition | Written; editorial work remains | `docs/` |
| Optional Rocq supplements under new names | Checked separately; published | `supplements/rocq/validation.json` |
| Further Rocq declaration naming | Checked and applied | `docs/ROCQ_NAMING_PASS.md` |
| Agda generic module placement and public naming | Checked and applied | `docs/AGDA_NAMING_PASS.md` |

All three original archives were SHA-256 verified before migration. Their
hashes and original locations are in `frozen/manifest.json`.

The migration reorganizes 216 Rocq project modules and 520 Agda project modules,
plus external clients. It preserves the general section, carrier, comparison
and Hopf-assembly machinery. Vendored proof sources are unchanged. It removes
209 repeated internal assumption-print commands; independent external reports
and the recursive Rocq check remain mandatory. A speedup is not yet established.

Two initial Rocq attempts failed: one found an unrenamed logical root in the
driver; the other found a module/type name collision in the renaming script.
Both were corrected and the subsequent fresh builds passed. Failed attempts remain in
the evidence directory and are not counted as successful validation. No axiom,
assumption, universe rule or proof was added to fix them.

Native build snapshots remain immutable during checks. Packaging checks the
exact proof-source hashes against those snapshots and records metadata
differences. New packages must not inherit success merely from baseline timings.

Remaining library work includes scope-aware helper naming, formatting,
import/privacy review and further upstream interface review, including the
supplement interfaces. See `docs/STYLE_REVIEW.md`. No mathematical obligation
for the four advertised H-spaces and Hopf fibrations remains open.

The final Dune build passed: 371 objects in 1467.991 seconds. It is separate from
the recursive kernel audit. Both final naming acceptance checks and the matching
Dune check passed before promotion; `docs/naming-promotion.json` records it.
The previous library layout was archived, and its source trees remain preserved
in `migration-input/library-layout-validated/`. The separately checked supplements
are published under `supplements/rocq/`. Packaging writes a verified ZIP before
updating `../uniform-hopf-releases/latest.json`.

<!-- BUILD-SNAPSHOT -->

## Latest release binding

Archive status at 20261120T220609.795186Z: **validated**. See `BUILD_BINDING.json`.

| Language | Current run | Elapsed seconds | Proof-source match |
|---|---|---:|---|
| rocq | complete | 2508.143 | True |
| agda | complete | 4808.797 | True |

Elapsed values for running checks are provisional; resource peaks belong to finished receipts.

The separate Dune source/configuration validation is **passed**; its own log is in `validation/`.
