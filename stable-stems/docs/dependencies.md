# Shared sources and verification

See the [consolidation guide](../../CONSOLIDATION.md) for the changes since the integrated release.

## Repository layout

The [release manifest](../release.json) selects exactly one repository file for each path in the standalone package. Agda sees a single checked source for every imported name.

* [src](../src) contains 813 additional project modules. [client](../client) contains 19 entry points.
* The existing BS³ and grid source locations supply the shared project modules. The stem calculation uses both the BS³ geometry and the Steenrod operations developed for Hopf invariant one.
* Of 425 vendored Cubical modules, 405 come from existing pinned locations. [vendor](../vendor) contains the remaining 20. The packaging step gathers them under one Cubical 0.9 library root.
* The package uses the original [repository notices](../../NOTICE.md) and component licenses. [Provenance](../provenance.json) records the historical inputs. [The integration manifest](../integration.json) records replacements and the additional dependency on EMLoopEquivalence.

Use the generated package to work with the assembled Agda sources. Point an editor at the single staged `cubical/cubical.agda-lib` plus the staged `client` and `source` include directories. Registering all historical vendor directories at once can introduce ambiguous imports.

## Compatibility of shared proofs

The pole calculations now compare two readings of a single dependent diagram before substituting the pole coordinates. Both `At.images` signatures are preserved. The finite-edge proof abstracts the motion and the chart, and the star charts share a dependent table. These changes can affect code that unfolds the proof bodies.

The HIO calculation exports the differential and its square-zero law from the same specialization. The two page-size formulas specialize a lemma about arbitrary finiteness witnesses. Their displayed cardinality `row j .snd .fst` is definitionally equal to `size j`.

In [ColoredJoinTotalBoundary](../../grid/hopf-invariant-one/project/HopfInvariantOne/Geometry/ColoredJoinTotalBoundary.agda), `At.AtDegree.T` and `At.AtDegree.L` now forward only `connecting`. This avoids copying two entire long exact sequences at each use. Callers that accessed their other fields should instantiate [CofiberCohomologyConnecting.Sequence](../../grid/hopf-invariant-one/project/HopfInvariantOne/Geometry/CofiberCohomologyConnecting.agda) with `upper G d` or `local-step G d`, respectively. The change passed checks of all 41 direct consumers of the three edited HIO files in checkpoint 39.

## Checks

The source packer checks each input digest against the release. Its byte-level ZIP comparison uses the Linux Python 3.12.3 and zlib 1.3 output format. The repository's earlier published records apply to their original inputs.

The parallel runner starts with zero compiled interfaces. It computes the source import closures and compares them with the [declared schedule](../parallel.json). Each task owns a disjoint set of fresh modules. Shared prerequisites finish before their consumers start. The runner compares every fresh module, source location and dependency set with Agda's output. The last driver imports all 19 clients together. Its graph must cover every source in the manifest, and the foundations audit must report no violations.

The default scheduler uses up to seven compiler processes and a 20,900 MiB reservation budget on a machine with approximately 27 GiB of RAM. Use `--jobs 1` for serialized execution. The budget is an estimate. Each process also has its own heap limit. The earlier [staged runner](../tools/build.py) retains its separate [plan](../plan.json).

The stem build checks precisely the dependencies of its clients. The independent public clients of BS³, the full Hopf-invariant-one proof and the uniform grid development have separate verification scopes. See the [original optimization guide](../../OPTIMIZATION.md).

## Incremental checks

[recheck.py](../tools/recheck.py) compares current sources with the pinned release and follows the original compiler graph from each change to its downstream clients. It stages the current sources in a new directory and copies only interfaces outside the affected set. Explicitly named targets are always rechecked. The baseline build is read-only. The result is a scoped development receipt with a compiler log, graph and foundations audit.

This command supports edits to modules already in the release manifest. Adding or removing modules, changing the library descriptor or preparing another release requires an updated inventory and a new cold check. Keep the pinned baseline and release metadata unchanged during development. For an edit in a shared module, check the affected public clients of the other branches separately.
