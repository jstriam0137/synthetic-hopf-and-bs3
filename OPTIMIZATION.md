# Checking the optimized Agda constructions

These instructions cover the BS³ comparison, the uniform Hopf construction and Hopf invariant one. Their public clients retain their statements. Code that imported removed helper definitions may need changes. For the stem calculations see the [separate build guide](stable-stems/README.md).

Distinguish targeted checks, checks reusing dependencies and complete cold builds when reporting times. Earlier release manifests and receipts refer to their frozen inputs. Their hash checks will reject edited sources. Use the checker below for the current tree.

## Compiler and source pins

Use the recovered Linux runtime directory containing `agda` and `data/`:

- Agda release: `v2.9.0-rc3` (the executable reports `2.9.0`).
- Agda source commit: `401135ce6525694bb9094159cecba77ddf115b73`.
- Required executable SHA-256:
  `bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49`.
- Vendored Cubical 0.9 source commit:
  `c37782bb4e382dc41035e0970409a0c17b55e6ce`.

The checker verifies the executable digest before running. It enforces
`--safe`, obtains full Cubical mode from the project sources and library flags,
and checks that all project/client sources declare full Cubical mode. It does
not impose a global Cubical flag on compiler builtins, whose own mode must be
respected. No upstream Cubical source or compiler source is changed.

## Shared uniform Hopf sources

The uniform and Hopf-invariant-one scopes use one canonical package at
`grid/shared/src/Hopf/`. Their branch-local sources keep their original roots;
the shared package contains only common modules and imports no branch-local
module. Each scope retains its own pinned Cubical subset. No Agda module is
renamed, and no mathematical source body changes in this layout refactoring.

The native `synthetic-hopf` and `hopf-invariant-one` libraries depend on
`synthetic-hopf-shared`. For editor use, register
`grid/shared/synthetic-hopf-shared.agda-lib` alongside the chosen branch library
and that branch's Cubical library. Register only one Cubical 0.9 location for a
session. The bounded checker writes this scope-specific library registry itself.

In normal mode, `shared_source_root` in each receipt points to `grid/shared`.
Inventory keys beginning with `shared/` resolve relative to that root; all other
keys resolve relative to `source_root`. With `--clean`, the checker copies the
shared package once under the run's source directory and checks its sources and
configuration before and after the run. Comparison snapshots use the same
staging convention. Existing module-name targets and branch-relative paths such
as `--target src/Hopf/Geometry/GridBilinear.agda` remain accepted.

Sharing removes duplicate physical files and may let compatible interfaces be
reused across scopes. The logical module closure of each public client is
unchanged. This is not a new whole-build timing result; source relocation can
also require ordinary Agda interface revalidation.

## Bounded public-client checks

From the repository root, set `AGDA_RUNTIME` to that runtime directory and run
one scope at a time:

```sh
python3 check_optimized.py --scope grid --clean --compact --timeout 300 --heap 4096
python3 check_optimized.py --scope bs3  --clean --compact --timeout 300 --heap 4096
python3 check_optimized.py --scope hio  --clean --compact --timeout 300 --heap 4096
```

Alternatively pass `--runtime /absolute/path/to/runtime`. The timeout is the
total budget for the selected scope, not a claimed completion time. The heap
argument is in MiB and constrains GHC heap use; peak process RSS can differ.
The BS³ scope checks its four clients sequentially within that total budget.

| Scope | Public clients |
| --- | --- |
| `grid` | `Hopf.Tests.Spheres.HopfSpheresClient` |
| `bs3` | `DeloopingHopfClient`, `Selected059Client`, `SelectedHopfClient`, `ThirdProjectionClient` |
| `hio` | `SphericalDimensionClient` |
| `comparisons` | `AllHopfComparisons` (the independent grid comparison supplement) |

`Selected059Client` checks the four explicit selected-product comparison
contracts. Its producer dependencies are already reached by `SelectedHopfClient`;
the additional target checks the independent public wrapper itself.

Each `--clean` invocation creates a separate source-only snapshot, including
the required library configuration and private compiler data. It requires zero
initial project, Cubical, and primitive interfaces. The source and compiler-data
inventories are checked again after the compiler exits. Runs are retained in a
new directory; `--runs /absolute/path` changes its parent. Nothing is deleted
from an earlier run.

## Grid comparison supplement

The independent comparison supplement consumes the accepted uniform-grid core.
It is a separate scope from the BS³ selected quaternionic/loop comparison:

```sh
python3 check_optimized.py --scope comparisons --clean --compact \
  --cubical-root /absolute/path/to/cubical-0.9 --timeout 300 --heap 4096
```

`--cubical-root` denotes a source tree containing `Cubical/` at the pinned
commit above. The checker uses only the listed additional files from that tree
and verifies each file's exact SHA-256 and size against
`comparison-cubical-pins.json`. It does not trust a version string, Git metadata,
or the tree's other source files, interfaces, or library configuration.

The grid's vendor subset needs 33 additional Cubical files for this supplement.
The checker first looks in the grid, HIO and BS³ vendor subsets; 22 currently
exist in HIO/BS³ with the required hashes. The other 11 need `--cubical-root`.
The option can be omitted if every required file is already available in those
subsets. Missing files and any chosen file's hash mismatch stop staging before
the compiler starts. The pin manifest also protects the native grid, shared-package and Cubical
library configurations.

Every comparison run creates a temporary snapshot of the exact accepted grid
scope under its run directory. The submitted positive modules and supplement
sources/clients are copied unchanged under `client/` at their declared module
paths; the 33 pinned additions go under the existing Cubical library root.
Module collisions, mismatched module paths, and extra/changed library
configurations are rejected. No permanent core copy or additional vendored
library files are created in the repository. `source-origins.json` maps every
staged source/configuration to its original path and hash and records any copied
core interfaces.

With `--clean`, no core, supplement, library or compiler primitive interfaces
are copied, and the zero-interface gate still applies. Without `--clean`, the
snapshot may copy the accepted grid's existing interfaces and reuse compiler
builtin interfaces. The supplement and newly recovered library additions are
fresh; Agda performs its normal option/dependency checks on every copied cache.
No cache-validity checks are disabled. The original source trees are unchanged.

For a narrow comparison target, use its module name or staged path, for example
`--target Hopf.Comparisons.RealFamily` or
`--target client/Hopf/Comparisons/RealFamily.agda`. The default
`AllHopfComparisons` imports `AllSubmitted`, both lower-family comparisons,
`FiniteProjectionClient`, and `Order240Client`. The last client is conditional
on `Order240Inputs`; a successful check is not an unconditional exact-order-240
result. The repository does not yet identify the BS³ product with the
independent grid product, and this scope does not claim that comparison.

## Targeted experiments and interpretation

For a bounded check of a particular module with the current dependency cache:

```sh
python3 check_optimized.py --scope hio \
  --target HopfInvariantOne.Geometry.FiniteAdamsStageResolution \
  --compact --timeout 90 --heap 4096
```

`--target` also accepts a scope-relative source path. Omitting `--clean` permits
Agda to reuse valid interfaces and writes fresh interfaces beside the supplied
sources or into the library's native `_build` directory. Agda still checks its
option and dependency hashes. A manually copied interface is not evidence that
the compiler reused it, and an existing interface after interruption may be
stale. Preserve the source/flag context and compare interface timestamps with
the actual checking starts when locating an unfinished prerequisite.

Each run records the exact command, compiler and driver digests, source
inventories, initial interface count, language-option audit, checking log,
dependency graph when emitted, wall time, CPU time, and exact compiler-child
peak RSS from `wait4`. The checker runs one compiler at a time and uses one GHC
runtime thread. Exit 0 means every selected target checked successfully with
unchanged inputs. Exit 124 means the time budget was reached. Other unsuccessful
exits retain the compiler's error and any heap-exhaustion diagnostic in the log.

For a matched optimization comparison, keep the compiler, flags, dependency
cache and fresh target scope equal. Do not compare a cold closure against one
warm target, sum overlapping dependency checks as if they were independent, or
interpret the last printed module as the unfinished module without checking
its interface timestamp. These distinctions are essential when assessing the
few-minute goal and the tradeoffs in memory, allocation and source size.
