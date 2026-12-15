# Checking cost and scope

The [receipt](receipt.json) covers the final supplement. The comparison point is the verified ninth-stem package from 15 December 2026, before identification of the stable Toda bracket. Both use the same verified stable-stems v0.3.0 source archive and Agda 2.9.0 executable. The [replay guide](README.md#replay) gives the commands.

## Agda measurements

Each row is one invocation for the supplement over the cached release and one invocation with the supplement interfaces also cached. The first invocation checks every local proof from source. Each cached invocation checks a new client and rebuilds zero proof modules. Timing excludes building the base release, staging files and running the subsequent foundations audit. RSS is peak resident memory. Allocations are cumulative and may greatly exceed peak RSS. Seconds measure wall time and GiB use powers of two.

| Build | Profile | Fresh s | RSS GiB | Allocated GiB | Cached s | RSS GiB | Allocated GiB |
|---|---|---:|---:|---:|---:|---:|---:|
| Previous ninth stem | reference | 240.451 | 12.21 | 710.43 | 21.977 | 8.99 | 47.45 |
| With Toda comparison | reference | 248.905 | 12.21 | 719.05 | 22.898 | 8.82 | 47.39 |
| Same sources | large-block | 245.129 | 11.99 | 718.49 | 20.962 | 8.78 | 47.41 |
| Public re-exports | large-block | 249.195 | 11.99 | 705.53 | 22.127 | 8.69 | 47.19 |
| Final supplement | large-block | 232.618 | 11.99 | 676.98 | 20.261 | 8.70 | 47.19 |

Relative to the previous package, the final fresh check changed by **-3.26% in time**, **-1.86% in peak RSS** and **-4.71% in allocation**. The cached time changed by **-7.81%**.

Both profiles use one Agda runtime capability. The reference profile uses `-F1.25 -A8M`. The large-block profile uses `-F1.22 -A32M`. The two middle measurements before the export change isolate the profile choice on identical sources. The public re-export run overlapped a separate proof experiment for part of its duration. Small wall-time differences from single runs can reflect machine load. The final and previous packages differ in both proof content and runtime settings.

## Source and interface size

| Measure | Previous | Final | Change |
|---|---:|---:|---:|
| Agda modules | 284 | 269 | -5.28% |
| Files in final proof layer | 30 | 15 | -50.00% |
| Source lines | 32,689 | 33,360 | +2.05% |
| Dependency nodes | 3,348 | 3,333 | -0.45% |
| Supplement interface bytes | 50,130,814 | 46,488,852 | -7.26% |

Counts include all local proof modules reachable through `NinthStemPackage`. Source lines include comments and blank lines. The final layer now includes the comparison itself and the reusable cofiber lemmas. Earlier layers have 254 modules. The graph also includes 3,064 release, library and primitive nodes. The generated top-level client is excluded.

* Replacing module applications with public re-exports in `MooreStems`, `NinthSuspensions`, `NinthHopf` and `NinthStemPackage` reduced compiled interfaces from 50,281,224 to 46,553,845 bytes on the same proof bodies. A separate Agda client checked the public names and the example from the guide.
* [HigherStems.EtaCube](src/HigherStems/EtaCube.agda) now uses [LowProducts.η³≡12ν](src/LowProducts.agda). The common proof uses sum elimination for the final two cases. This removes 72 lines across the two modules and keeps the literal suspended maps used by later proofs.

## Local edits and assurance

On a separate copy of the first consolidated build, a comment edit in `MooreToda` rebuilt exactly `MooreToda`, `SphereThroughNine` and `NinthStemPackage`. That incremental check took 35.599 s and peaked at 9.01 GiB. The re-export edit rebuilt exactly its four modules. These two tests ran concurrently to check invalidation. An unchanged inventory with unchanged sources yielded an empty rebuild set. A changed module inventory was rejected.

Use `--reuse` only with a trusted local build. The final receipt was generated without that option. The fresh and cached graphs agreed on module membership. There were no supplement warnings and no foundations audit violations. The pinned upstream sources still emit warnings.
