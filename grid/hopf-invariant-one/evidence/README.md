# Clean laptop replay

The source-only WSL2 replay on 3 December 2026 completed the endpoint, the independent client and foundations audit in **13,285.241 seconds**. The continuous monotonic timer covered dependency compilation through final validation. Toolchain installation, source staging/preflight and the final host inventory were outside the timed interval. The installed Agda runtime, project, Cubical and builtin sources were pinned. All 33 compiler invocations succeeded. [Receipt and commands](clean/receipt.json) · [Build order](clean/plan.json)

| Measurement | Recorded value |
| --- | ---: |
| Wall clock | 3 h 41 min 25.241 s |
| Strict time target | < 7,200 s |
| Time over target | 6,085.241 s |
| CPU, user / system | 13,197.413 s / 122.979 s |
| Sampled peak aggregate process RSS | 18,058,776 KiB (17.22 GiB) |
| Sampled peak aggregate process swap | 0 KiB |
| WSL swap at start / end | 64,720 KiB / 64,720 KiB |
| Concurrency | 1 compiler, 1 GHC capability |
| External client closure | 2,712 project + 387 Cubical + 21 compiler + 1 client |

The sampler summed RSS across the driver and its descendants every 0.5 s. Shared mappings can be counted in more than one process, and the sampler can miss shorter peaks. System-wide WSL swap counters recorded four page-ins and zero page-outs. These counters include other WSL activity. [Resource samples](clean/resources.csv) · [Host before](clean/host-before.json) · [Host after](clean/host-after.json)

## Where the time went

| Compiler stage | Wall time |
| --- | ---: |
| `Hopf.Spheres.UnitSectionsThroughRefinement8` | 3,104.474 s |
| `Hopf.Carriers.RankBounded.CanonicalEvaluation8` | 3,066.843 s |
| `HopfInvariantOne.Continuation.WangCutoffBase` | 2,392.087 s |

Each timing includes dependencies first reached in that stage. Together these stages account for 64.5% of the measured wall time. The classification declaration and fresh external client stages took 78.810 s and 38.533 s respectively. The JSON receipt retains every stage, timed command, CPU reading and graph/log digest.

## Reading the evidence

`clean/` contains the complete stage logs and graphs, original source-pool inventory, compiler pins, static plan, host snapshots, final closure and audit, and resource samples. The original staging pool contained additional checkpoint sources. The shipped source files correspond exactly to the compiler-confirmed client closure. The standalone driver preserves its verified source digest and compile order while sourcing the files from the supplement. Archived copies of the historical scripts in `clean/original-driver/` document how the measured run was executed.

For publication, workstation account and run paths were replaced with neutral names such as `$RUN` and `$RUNTIME`. Hash fields that refer to path-normalized files were updated to identify the distributed bytes. Timings, exit codes, resource readings, proof-source hashes and dependency membership are preserved. The correspondence file gives both original and published hashes, including the original receipt digest, for independent comparison with the private replay. [Original and published digests](PUBLIC-DIGEST-MAP.json) · [Endpoint closure](clean/endpoint-closure.json) · [Verified client audit](clean/verified-foundations.json)
