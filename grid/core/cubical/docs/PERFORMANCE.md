# Source-only build measurements

Generated from the preserved receipts. All core rows cover all four algebras,
including the real case. These are whole-build measurements, not per-case totals.
Rocq acceptance includes recursive kernel validation; a Dune row is compilation only.
Compiler installation is excluded. The supplement repeat has a larger source closure.

| Run | Result | Seconds | Workers | Sampled RSS (GiB) | Swap (KiB) |
|---|---|---:|---:|---:|---:|
| [Original Rocq core](../frozen/ordinary-rocq-four-structural-with-evidence.tar.gz) | passed | 2565.069 | 6 | 2.162 | 0 |
| [Original Agda core](../frozen/cubical-agda-four-with-evidence.tar.gz) | passed | 4844.974 | 3 | 17.391 | 0 |
| [Repeat Rocq core plus supplements](../frozen/ordinary-rocq-four-and-manuscript-source-and-evidence.tar.gz) | passed | 3170.306 | 6 | 2.181 | 0 |
| [agda-20261120T190907Z](../validation/agda-20261120T190907Z/evidence/receipt.json) | passed | 5251.400 | 3 | 17.394 | 0 |
| [agda-names-20261120T203654Z](../validation/agda-names-20261120T203654Z/evidence/receipt.json) | passed | 4808.797 | 3 | 15.287 | 0 |
| [dune-20261120T194353Z](../validation/dune-20261120T194353Z/result.json) | compile-only passed | 1475.686 | 2 | unmeasured | unmeasured |
| [dune-names-20261120T201602Z](../validation/dune-names-20261120T201602Z/result.json) | compile-only passed | 1467.991 | 2 | unmeasured | unmeasured |
| [rocq-20261120T192317Z](../validation/rocq-20261120T192317Z/evidence/receipt.json) | passed | 2508.596 | 6 | 2.193 | 0 |
| [rocq-names-20261120T200211Z](../validation/rocq-names-20261120T200211Z/evidence/receipt.json) | passed | 2508.143 | 6 | 2.185 | 0 |
| [supplement-names-20261120T210840Z](../validation/supplement-names-20261120T210840Z/evidence/receipt.json) | passed | 1032.305 | 1 | 0.399 | 0 |

## Unsuccessful or incomplete attempts

| Run | Result | Evidence |
|---|---|---|
| dune-20261120T194232Z | failed | [record](../validation/dune-20261120T194232Z/result.json) |
| rocq-20261120T190907Z | failed | [record](../validation/rocq-20261120T190907Z/evidence/receipt.json) |
| rocq-20261120T191020Z | failed | [record](../validation/rocq-20261120T191020Z/evidence/receipt.json) |

## Measurement limits

RSS is the maximum sampled sum across each driver’s descendant processes; it
is not a continuously measured upper bound or the laptop’s total RAM consumption.
The migration and naming runs overlap with other checks on the same laptop.
Differences in their times therefore do not establish a causal optimization or
a language-performance ranking. Running jobs are omitted until their final
evidence is collected. The live dashboard supplies their provisional elapsed times.

`performance.json` records the exact receipt hashes, archive members and scopes.
Failed or interrupted attempts remain in `validation/`; they are not silently
counted as successful measurements. The actual source binding for the currently
distributed code is `../BUILD_BINDING.json`, not merely the most recent table row.

See [environment.json](environment.json), [build instructions](BUILDING.md) and
[optimization scope](OPTIMIZATION.md) for the host, toolchains and controlled changes.
