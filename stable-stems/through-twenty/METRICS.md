# Checking stems 14–20 and the summary

The [combined replay](../../SUMMARY.md#reproduce-the-check) built 2,390 modules from source over pinned prerequisite builds. Each selected module was checked exactly once. There were no warnings from these modules. The [verification record](../../summary-receipt.json) counts warnings in dependencies separately. The [source inventory](sources.json) includes the statement and verification files at the root.

| Stage | Purpose | New modules | Elapsed (s) | Peak RSS (GiB) |
|---|---|---:|---:|---:|
| Summary | Statements and table with Cubical alone | 2 | 2.620 | 0.48 |
| Batch01 | Earlier diagonals | 1,061 | 712.170 | 16.81 |
| Batch02 | Further diagonals, products and primary calculations in stem 20 | 813 | 791.491 | 21.22 |
| Batch03 | Lifts and changes of nullhomotopies | 489 | 353.719 | 11.51 |
| Batch04 | Explicit chart and simultaneous certificate | 22 | 105.790 | 20.04 |
| Batch05 | Geometry, Hopf invariant one and the combined verification | 3 | 150.504 | 24.12 |

The largest process used 24.12 GiB of resident memory. The default 25,000 MiB cap applies to the Agda heap. Leave additional room for the rest of the process and the operating system. The first stage loads only Cubical and Agda dependencies. You can [run that stage separately](../../SUMMARY.md#check-just-the-statements-and-the-table) to read the statements and compute entries.

## Reading the warnings

The final import reports 1,405 warning lines from pinned prerequisites. Of these, 1,339 concern indexed pattern matches. Agda checks the clauses, but the affected functions can get stuck when applied to transports. Another 60 concern imports of names that the module does not export and 6 concern redundant private declarations. Counts refer to lines in this batch alone. Loading a dependency in another batch can repeat a warning. The replay driver leaves these warnings visible in the logs.

## Effect of the changes

The first two builds classified the twentieth stem up to a truncated equivalence. The second consolidated those proofs. This release adds the [choice of generator](TWENTY.md), the full family of equivalences and the comparison of the generator with the uniform table. The last column compares this release with the first build. The three builds differ in mathematical content.

| Measure | First build | Consolidated | Explicit charts | Change |
|---|---:|---:|---:|---:|
| Agda modules | 2,640 | 1,914 | 2,390 | -9.5% |
| Source lines | 231,123 | 230,001 | 289,071 | +25.1% |
| UTF-8 source bytes | 11,095,008 | 11,077,642 | 14,002,533 | +26.2% |
| Interface bytes | 532,115,117 | 413,273,833 | 499,465,164 | -6.1% |
| Imported modules in the final check | 8,807 | 7,620 | 8,097 | -8.1% |
| Agda elapsed time (s) | 3,214.308 | 2,175.708 | 2,116.294 | -34.2% |
| CPU time (s) | 3,128.304 | 2,116.104 | 2,119.392 | -32.3% |
| Peak resident memory (KiB) | 27,740,124 | 23,094,648 | 25,289,392 | -8.8% |
| Maximum live heap (bytes) | 30,131,539,512 | 20,977,024,480 | 24,450,497,824 | -18.9% |
| Allocated bytes | 8,475,736,055,672 | 6,292,785,890,640 | 5,856,077,779,288 | -30.9% |

All three runs used the pinned compiler, one GHC capability and cached interfaces for earlier releases. Elapsed time sums the successful Agda processes, excluding prerequisite builds, preparation and lock waits. The first build needed a retry with a 30,000 MiB heap for its final check. The table excludes the failed attempt. Peak RSS is the largest process reading reported by Linux. GHC reports maximum live heap and cumulative allocations. These are individual runs.

## Changes to the proofs and replay

* [The octonionic product](src/OctonionicMultiplication.agda) now comes from the BS³ construction used elsewhere in the proof. [The obstruction](src/OctonionicExclusion.agda) takes an H-space structure as input. The separate uniform construction remains in the project.
* [Repeated doubling](src/DyadicPowers.agda) is available independently of the exact sequence of the binary tower. The proofs use narrower imports, and adjacent calculations with private auxiliary lemmas share a file.
* [Four simultaneous transpositions](src/FourSwaps.agda) have a common contraction compatible with the norm. This supplies eight comparisons of coordinate permutations in the smash-square calculations.
* The smaller [Adams resolution](src/AdamsProfiles.agda) takes the initial columns from the [larger table](src/StableProfiles.agda). The two contracting homotopies have separate checks.
* The [tower estimate](src/TowerPrimary.agda) uses a named endpoint. Bounds from several starting filtrations share a single proof of divisibility there. The [bound at the third stage](src/SixteenEstimate.agda) also supplies the surjectivity calculation in [RhoEtaReading](src/RhoEtaReading.agda).
* The [coordinate of a doubled lift](src/TowerDoubleLift.agda) and the [restriction to the kernel](src/SphericalBoundary.agda) are common to the binary calculations. In stems 19 and 20 a [single exponent bound](src/PowerTorsion.agda) replaces the arguments for individual powers.
* [Adem normalization](src/PointwiseAdemNormalForm.agda) removes zero summands and the identity square directly in the path of operations. The degree-specific relations use this calculation before passing to cohomology. For identities between cohomology classes, [graded words](src/CohomologyAdem.agda) let Agda check the common output degree.
* [Descent from a connected family](src/ConnectedChoice.agda) supplies the chosen half in the twentieth stem. The computation law identifies that half with the result from any tower.
* The [batches](batches.txt) reuse earlier results within each Agda process. The [driver](replay.py) counts modules in Agda's import trace and checks that every selected file was type-checked.
