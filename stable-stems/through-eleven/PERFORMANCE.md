# Checking cost and scope

The [receipt](receipt.json) covers the extension over a verified through-nine build. All runs used the pinned Agda 2.9.0 executable, the same base inventories, one capability and the `large-block` profile. Use the [replay commands](README.md#replay) to repeat the checks. The [earlier measurements](../through-nine/PERFORMANCE.md) cover the preceding stage.

## Agda measurements

Each fresh check imports the entry point with no interfaces for the new sources. A second client tests the cached import. Elapsed time in seconds excludes staging, the preceding releases and the subsequent audit. Peak RSS and cumulative heap allocation are in GiB. Allocation includes memory reclaimed during the check.

| Source set | Fresh s | RSS | Allocated | Cached s | RSS | Allocated |
|---|---:|---:|---:|---:|---:|---:|
| Initial consolidation | 235.763 | 11.73 | 666.08 | 26.678 | 10.17 | 55.34 |
| Revised exports | 237.360 | 12.58 | 639.63 | 30.159 | 9.99 | 54.73 |
| v0.5.0 | 216.736 | 11.92 | 644.56 | 23.234 | 10.01 | 54.88 |
| v0.5.1 | 214.328 | 11.99 | 650.83 | 25.365 | 9.89 | 55.09 |

The first two runs covered the same 377 modules, including the low tenth stem and the critical sphere S¹². Replacing chains of module aliases with direct public exports reduced interface size from 79.71 to 71.11 MiB. Total allocation fell in both checks. The fresh check used more peak memory and took slightly longer. These are individual runs, so small timing differences are inconclusive.

The v0.5.0 release also includes the two unstable splittings on S⁵ and S⁶. Its workload differs from the first two runs. Before consolidation, the same mathematical development occupied 490 source files. Moving single-use helpers into private submodules of their consumers reduced this to 384 files.

Version 0.5.1 adds the low-sphere calculation, the general splitting lemma and the comparison on the next diagonal. It reuses the desuspension argument from [ElevenLowExponent](src/ElevenLowExponent.agda). The extra ten modules add 996 lines across the extension, including changes to existing modules. The measurements below are for v0.5.1.

| Final check | Value |
|---|---:|
| New modules | 394 |
| Source lines including comments and blanks | 52,711 |
| Extension interfaces | 73.74 MiB |
| Combined dependency nodes | 3,709 |
| Proof modules rebuilt on cached import | 0 |
| New warnings | 0 |
| Foundations audit violations | 0 |

## Scope of verification

The [replay script](replay.py) checks the source hashes for both preceding stages, the Agda executable, the primitives and the library settings. It checks every local module, verifies that both imports have the same dependency graph, and audits the combined sources. The warning count refers to the extension. Imported dependencies retain their existing warnings, including warnings about computation of indexed pattern matches under transport.

The checker compares the base against its recorded inventory and reuses the interfaces produced by that verified build. For an independent replay from source, begin with a fresh base build. Timings and interface bytes are measurements of this run and need not agree across environments.
