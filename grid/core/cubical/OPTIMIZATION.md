# Cubical Agda build and proof changes

This page records the frozen release and its measured build. For the current checkout, use the [optimization checker](../../../OPTIMIZATION.md). Source links below follow the current layout; archived commands, scripts and receipts retain their original inputs.

From `agda/`, run the following command with the pinned compiler installed. The build starts with project and Cubical sources, checks the four Hopf rows and five external clients, compares the resulting import graph with the manifest, and audits the source closure.

```sh
AGDA=/path/to/pinned/agda python3 build.py
```

The acceptance figures, source hashes, host pagefile and WSL swap observations are in [the comparison](optimization-evidence/optimization-audit.json). The [full receipt](optimization-evidence/receipt.json) records the command lines, ordering, CPU use and the peak sampled sum of process-tree RSS. The original reference is the 4,808.797-second clean validation of the published, named library. The earlier records under `agda/laptop-evidence/` are part of that distribution’s authenticated history. [Original reference receipt](optimization-evidence/baseline/receipt.json)

## The two proofs

At grades seven and eight the interpolation already obtains its entire normalization path over a region by restricting the one over the universal region. The old starting comparison applied the cochain composition theorem independently over the given region. The new proof applies the theorem once over the universal region and maps the composite, including its homotopy to the specified path, through the actual cochain restriction. The helper `restrictComposite` combines the inverse of `cong-∙` with congruence of the supplied path comparison. It works for arbitrary types and arbitrary functions. The construction uses neither a truncation nor uniqueness of a cochain normalization. [Neutral lemma](../../shared/src/Hopf/Foundations/NormalizedSourceComposition.agda) · [Grade seven](../../shared/src/Hopf/Carriers/LocalOperators/CarrierRefinementEvaluation7.agda) · [Grade eight](../../shared/src/Hopf/Carriers/Boundary/Frames/CarrierRefinementEvaluation8.agda)

At grade eight `FrameComposition.mapAgreement` proves functoriality of the cellwise composite directly for every function out of the frame. Its second filler maps the frame’s existing `pointwiseFill` through that function. The library theorem `compPath-unique` compares it with the usual composition filler. Instantiating this theorem with `unpack` gives the original type of `compositionAgrees` and leaves the transparent frame composition and its cell values intact. [Frame construction](../../shared/src/Hopf/Carriers/Boundary/Frames/FrameComposition.agda) · [Grade-eight instance](../../shared/src/Hopf/Carriers/Boundary/Frames/CochainPathComposition8.agda) · [Pinned Cubical Prelude](agda/dependencies/cubical/Cubical/Foundations/Prelude.agda)

## Computation at the interface

The grade-eight `compositionAgrees` declaration retains its original abstraction boundary. The transparent `startNormal7` and `startNormal8` proofs change their terms at an interior interval value. The second coordinate of the resulting `readerComparison` can therefore also compute differently. Their full public types and endpoints agree with the original signatures. The first coordinate of `readerComparison` still computes to the original interpolation at every interval value by `adjustStartMap = refl`. The package makes no higher-path equality claim between the two internal proof terms. The multiplication, H-space and fibration construction and all independent client sources have the original bytes. [Adjustment computation](../../shared/src/Hopf/Foundations/NormalizedPathAdjustment.agda) · [Endpoint producers](agda/AGDA-PRODUCERS.md) · [Joint client](agda/client/Hopf/Tests/Spheres/HopfSpheresClient.agda)

## Component measurements

With source-matched warm prerequisites on the developer server, the original grade-eight reader timed out at 1,800.079 seconds. The restricted proof checked in 18.478 seconds on the same CPU, with the same pinned compiler, runtime controls and prerequisites. The grade-seven restricted proof checked in 11.247 seconds. Those component trials used a private copy of the neutral helper. The final source puts it in the shared module and validates it as part of the full clean build. [Original reader trial](optimization-evidence/server-components/original-eval8/receipt.json) · [Restricted grade-eight trial](optimization-evidence/server-components/restriction/receipt.json) · [Grade-seven trial](optimization-evidence/server-components/rank-7/receipt.json)

The original grade-eight frame comparison took 439.227 seconds. The mapped-filler component checked in 1.172 seconds. These single-worker warm component trials used different CPU affinities on the same server, with the same pinned compiler and runtime limits. [Original frame](optimization-evidence/server-components/original-frame/receipt.json) · [Mapped filler](optimization-evidence/server-components/mapped-filler/receipt.json)

## Toolchain and style

The scheduler permits up to 7 workers and reserves at most 15,072 MiB across active compiler batches. Each compiler uses one capability and the original 8-GiB heap ceiling. Reservations come from earlier measured batches. The clean receipt contains the observed aggregate RSS and host pagefile sampling. The scheduler uses dependency and measured module costs to choose its ready batches. The GHC allocation nursery is 32 MiB per compiler. These settings control the compiler process and are independent of Agda’s typing rules. Compiler and builtin hashes, the Cubical sources, all external clients and the original import graph are checked in the release. [Build driver](agda/build.py) · [Manifest](agda/manifest.json) · [Compiler graph](agda/evidence/compiler-graph.dot)

The implementation uses named, universe-polymorphic lemmas in the established modules and directly reuses the pinned library’s composition and congruence results. The contributing and naming guides were retrieved at the same Cubical commit as the dependency, `c37782bb4e382dc41035e0970409a0c17b55e6ce`. Their SHA-256 digests are `49170515a4eb530d3838dac72e649093e3b8b14e70a4586af922eebe09b32960` and `0021f5ec2e70a8dc7cc716d48628aef5647fdb0456d63118f3a6b293d34cc6e9`. [Contribution guide](https://github.com/agda/cubical/blob/c37782bb4e382dc41035e0970409a0c17b55e6ce/CONTRIBUTING.md) · [Naming guide](https://github.com/agda/cubical/blob/c37782bb4e382dc41035e0970409a0c17b55e6ce/NAMING.md)

## Sixth normalized comparison

The reader constructs the complete path of normalized maps once on the universal region. It restricts that path to each subregion, including its unit history. The public local package and both coordinates remain available. [Checked proof](../../shared/src/Hopf/Carriers/Refinement/Local/CarrierRefinementEvaluation6.agda) · [Single-module development check](optimization-evidence/server-components/universal-six/receipt.json)

The dependency comparison follows the raw operation and the selected pole through 553 modules. All pre-existing definitions in those sources are unchanged. One shared module gained a 331-byte lemma after its former end. The reader's intermediate normalization proof now uses the universal region. Equality of the old and new higher proof terms themselves has not been established. [Source comparison](optimization-evidence/comparison/raw-and-unit.json)

During this laptop run a separate historical survey launched six short series of single-compiler jobs. Their durations sum to about 269 seconds. The build timings include the resulting contention. The reported peak is the process-tree sum for the delivered build. Windows memory sampling includes other processes. [Observed background activity](optimization-evidence/concurrent-archival-clients.json)
