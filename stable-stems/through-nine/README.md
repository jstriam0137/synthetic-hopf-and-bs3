# Stable stems through degree nine

This supplement uses the unchanged stable-stems v0.3.0 base. It computes the eighth and ninth stable stems, identifies their generators and follows them into the truncated sphere spectrum. The ninth-stem Toda bracket is exactly the set of indecomposable classes.

Start with [NinthStemPackage](src/NinthStemPackage.agda) for the public modules or [SphereThroughNine](src/SphereThroughNine.agda) for the ten groups in one Ω-spectrum. [Replay instructions](#replay) and [measurements](PERFORMANCE.md) are below.

## The eighth stable stem

The [group equivalence](src/EighthClassification.agda) sends the two generators of C₂ × C₂ to ν̄ and ση on S¹⁰ and on every subsequent sphere. The proof constructs [ν̄ as the unique value of ⟨ν, η, ν⟩](src/NuBar.agda), separates it from the composite ση, and proves that these two elements generate. The [product calculation](src/NineProducts.agda) gives ε = ν̄ + ση and ν̄η = ν³.

The [table of homotopy groups](UNSTABLE.md) includes all the unstable cases. In particular π₁₄(S⁶) ≅ C₂₄ × C₂ and π₁₆(S⁸) ≅ C₂⁴.

## The ninth Toda bracket

Write Cₘ for a cyclic group of order m. In π₉ˢ ≅ C₂³ use the ordered generators ν³, ση² and μ, with μ = E⁸μ₃ on S¹¹. For every choice of low Moore representative μ₃ we obtain

**⟨η, 2, 8σ₂⟩ = μ + span{ν³, ση²} = {(u, v, 1) | u, v ∈ C₂}.**

Here σ₂ denotes the 2-primary component 225σ. Thus the right entry is 120σ in C₂₄₀. The bracket has four distinct members. Its image modulo products is canonical. The proof makes no preferred choice of one of those four members.

[MooreToda](src/MooreToda.agda) gives the result both for the bracket of maps S²⁰ → S¹¹ with its two nullhomotopies and for the corresponding classes in the spectrum. In the following table the names are relative to `NinthStemPackage.Toda`.

| Declaration | Result |
|---|---|
| `comparison`, `canonical`, `nonzero` | The stable bracket and every low Moore choice give the same nonzero generator of the kernel of restriction to the bottom cell of Cη₁₇. |
| `contains` | E⁸μ₃ belongs to the specified Toda bracket on S¹¹. |
| `membership` | Sphere and spectrum membership agree. |
| `sphere-criterion`, `indecomposables` | Membership is equivalent to failure to factor through multiplication by η. No chosen basis is required. |
| `Chart.coordinates`, `Chart.spectrum-coordinates` | For a supplied low representative, membership is equivalent to the third bit being one. |
| `Chart.on-nine`, `Chart.on-ten` | Membership after stabilization is equivalent to the last bit being one on S⁹ and S¹⁰. |

The low representative is supplied under propositional truncation by [MuClassification](src/MuClassification.agda). Given one, the marked group equivalences are actual data. Without one, the unconditional classifications in degree nine are propositionally truncated. The coordinate-free membership theorems do not require picking a representative.

### Using the interface

An Agda client can use the bracket directly on the first stable sphere. The second theorem below describes membership on *all* eight inputs by equality of propositions.

~~~agda
{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PublicNinthClient where

import NinthStemPackage as P
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import SixClassification using () renaming (P to Bits)
open import MuClassification using (Candidate)
open import NinthStemCandidate using (module Bracket)

membership : (c : Candidate) → Bracket.Member (P.Stable.μ c)
membership = P.Toda.contains

chart : (c : Candidate) (v : fst Bits) →
  Bracket.Member (fst (fst (P.Stable.stable c)) v) ≡ (snd (snd v) ≡ (1 , tt))
chart = P.Toda.Chart.coordinates
~~~

## Why the two constructions agree

1. **Halve the attaching map.** Let K be the cofiber of degree eight on S⁵ and Q the cofiber of the attaching map t from ΣK to S³. The [low representative](src/LowMooreBracket.agda) is λ ∘ Σγ, where γ maps S¹¹ to Q and λ extends η₃ over ΣQ. The restriction of Σ⁹t to the bottom sphere is killed by four in π₁₅(S¹²) ≅ C₂₄. It therefore has a half killed by eight. This half extends over Σ¹⁰K. Vanishing of π₁₆(S¹²) identifies its double with Σ⁹t on all of Σ¹⁰K. See [MooreDescent.Halving](src/MooreDescent.agda).
2. **Compare extensions.** The factorization through degree two gives a map Σ⁹Q → M, where M = C(2 on S¹²), agreeing with the bottom inclusion up to pointed homotopy. Extend η over M and compare its pullback with Σ⁸λ. Their difference factors through Σ¹¹K. Every map from there to S¹¹ factors through the top sphere S¹⁷ since π₁₆(S¹¹) vanishes. After evaluating on the coextension, the difference is a product of degrees six and three. The [cone test](src/NineSpectrumCone.agda) kills that product. This is the content of `Ambiguity`, `Comparison` and `On.descends` in [MooreDescent](src/MooreDescent.agda).
3. **Identify the top projection.** A map S²⁰ → M projects to a class killed by two in π₂₀(S¹³) ≅ C₂₄₀. Its only possible values are zero and the suspension of the right entry of the bracket. In the zero case excision forces the map to come from the bottom cell, so its extension has zero test. This contradicts [detection of the low Moore class](src/NineDecomposables.agda). For the nonzero projection the test agrees with that of a Toda coextension. [MooreToda.Projection and Readout](src/MooreToda.agda) prove both steps.
4. **Recover all members.** The [Toda indeterminacy calculation](src/MuCoset.agda) and the [cone criterion](src/MuReadout.agda) give every element with that test value. The [positive-degree product factorizations](src/NineSpectrumImage.agda) and the [split injection by η](src/NineDecomposables.agda) identify all decomposables with the plane (u, v, 0). This proves the claimed equality of sets.

## Suspensions in the ninth stem

Let g generate π₁₁(S³), put b = E(Hopf ∘ g), and let q be the quaternionic Hopf image of the nonzero element of π₁₃(S⁷). Put s = σ₈η₁₅² and a = σ′η₁₄η₁₅, where σ′ generates π₁₄(S⁷). All bit sums below are modulo two.

| Group | Classification | Ordered generators |
|---|---|---|
| π₁₁(S²) | C₂ | Hopf ∘ g |
| π₁₂(S³) | C₂² | b, μ₃ |
| π₁₃(S⁴) | C₂³ | q, Eb, Eμ₃ |
| π₁₄(S⁵) | C₂³ | Eq, E²b, E²μ₃ |
| π₁₅(S⁶) | C₂³ | E²q, E³b, E³μ₃ |
| π₁₆(S⁷) | C₂⁴ | E³q, E⁴b, E⁴μ₃, a |
| π₁₇(S⁸) | C₂⁵ | s, E⁴q, E⁵b, E⁵μ₃, Ea |
| π₁₈(S⁹) | C₂⁴ | Es, E⁵q, E⁶b, E⁶μ₃ |
| π₁₉(S¹⁰) | ℤ × C₂³ | [ι₁₀, ι₁₀], E⁶q, E²s, E⁷μ₃ |
| π₂₀(S¹¹) | C₂³ | ν³, ση², E⁸μ₃ |
| πₙ₊₉(Sⁿ), n ≥ 11 | C₂³ | Further suspensions of the same three classes |

The low-dimensional proofs are in [LowClassification](src/LowClassification.agda), [MuClassification](src/MuClassification.agda), [NinthSuspensions](src/NinthSuspensions.agda) and [NinthHopf](src/NinthHopf.agda). On S⁹, [NineWhitehead](src/NineWhitehead.agda) identifies [ι₉, ι₉] with σ₉η₁₆ − η₉σ₁₀. Its composite with η₁₇ has coordinates (1, 1, 1, 0). The [last two suspension maps](src/NineClassification.agda) are

| Domain | Coordinate formula | Kernel generator |
|---|---|---|
| S⁹ | (t, x, y, z) ↦ (0, x+y, y+t, z) | [ι₉, ι₉]η₁₇ |
| S¹⁰ | (m, u, v, w) ↦ (u, v, w) | [ι₁₀, ι₁₀] |

[TenImage](src/TenImage.agda) orients the free summand by the actual Whitehead square. [NineProducts](src/NineProducts.agda) proves ε = ν̄ + ση and identifies the images of the four original axes with ση², ν³, ν³ + ση² and μ.

## The sphere spectrum

[SphereThroughNine](src/SphereThroughNine.agda) uses a single section `sphere≤ 9`. Its homotopy groups from degree zero through nine are

**ℤ, C₂, C₂, C₂₄, 0, 0, C₂, C₂₄₀, C₂², C₂³.**

`above` proves vanishing in all higher degrees of this section. The marks in degree eight are ν̄ and ση. In degree nine, `nu-cube`, `sigma-eta-square` and `moore` identify the three axes, and `moore-bracket` gives the Toda membership of the third. The theorem `compare` relates the sphere and spectrum charts for every cutoff 9+k.

## Reusable results

| Module | Application beyond the ninth stem |
|---|---|
| [SuspendedCofiber](src/SuspendedCofiber.agda) | Iterated pointed adjunction and additivity, extension and uniqueness, and comparison of extensions after applying a homomorphism that kills the collapse image. |
| [SuspensionComposition](src/SuspensionComposition.agda) | Composition under iterated suspension, preservation of integer degree and scaling by a degree map on any stable sphere. |
| [TodaCoset](src/TodaCoset.agda) | Indeterminacy of triple Toda brackets. |
| [NineKernel](src/NineKernel.agda) | Exactness for the first James attachment in its dimension range. |
| [TenImageCone](src/TenImageCone.agda) | Reduction modulo two of integral cup products in arbitrary positive degrees. |
| [TenImage](src/TenImage.agda) | Splitting an infinite cyclic kernel using a signed invariant and its parity. |
| [NineQuotient](src/NineQuotient.agda) | Choosing a complement to a binary kernel by testing a single coordinate. |

### Moving from the earlier ninth-stem package

Use just this supplement and the v0.3.0 base. The earlier dated supplements define overlapping module names. The public names under `NinthStemPackage` are the best starting point for clients. For direct imports, the table lists where to find the former helper modules. Some declarations now live inside submodules.

| Earlier helpers | Current location |
|---|---|
| `NineCoordinates`, `BinaryShear` | [NineClassification](src/NineClassification.agda) in `Coordinates` and `Shear` |
| `BinaryComplement` | [NineQuotient.Complement](src/NineQuotient.agda) |
| `NineQuaternion`, `NineComplex` | [NineProducts](src/NineProducts.agda) in `Quaternionic` and `Complex` |
| `NineKernelRim`, `NineKernelTorsion`, `NineKernelStable` | [NineKernel](src/NineKernel.agda) |
| `TenImageKernel`, `TenImageSplit`, `TenOriented` | [TenImage](src/TenImage.agda) |
| `TenImageCup` | [TenImageCone](src/TenImageCone.agda) |
| `NineDecomposable`, `NineDecomposableCone` | [NineDecomposables](src/NineDecomposables.agda) |
| `EpsilonLow`, `EpsilonLift`, `EpsilonCone`, `EpsilonSuspension` | [Epsilon](src/Epsilon.agda) |

## Replay

The supplement has one import root, `src/`. The v0.4.0 repository includes the required v0.3.0 base. Use the same pinned Linux runtime as the base. The executable reports Agda 2.9.0. Use the same vendored Cubical library as the release. On Linux or WSL, set `ROOT` to the repository root, `EXTRA` to this directory and `AGDA_RUNTIME` to the directory containing `agda` and `data/`. Use fresh output directories on the Linux filesystem.

If you already have the verified source archive and base build, skip the first two commands.

~~~sh
python3 -B "$ROOT/stable-stems/tools/pack.py" "$HOME/stable-stems-source.zip"
python3 -B "$ROOT/stable-stems/tools/fast.py" "$HOME/stable-stems-source.zip" \
  --runtime "$AGDA_RUNTIME" --output "$HOME/stable-stems-build"
python3 -B "$EXTRA/replay.py" --runtime "$AGDA_RUNTIME" \
  --package "$HOME/stable-stems-source.zip" --base "$HOME/stable-stems-build" \
  --profile large-block --output "$HOME/stems-nine-build"
~~~

The commands use the runtime profile recorded in the supplied receipt. Omit `--profile large-block` to use the reference settings from the previous package.

The [checker](replay.py) validates the release and compiler digests, copies the base, and builds every supplement module from the public entry point. It checks the graph again with cached interfaces and runs the release foundations audit. A successful run produces `receipt.json`, `foundations.json`, Agda logs and dependency graphs. The included [receipt](receipt.json) records the source hashes for this snapshot.

### Recheck a local edit

Use a previously verified local supplement build as a cache. Keep that directory unchanged and edit the sources in `$EXTRA/src`. A new run can then skip unchanged proofs.

~~~sh
python3 -B "$EXTRA/replay.py" --runtime "$AGDA_RUNTIME" \
  --package "$HOME/stable-stems-source.zip" --base "$HOME/stable-stems-build" \
  --profile large-block --reuse "$HOME/stems-nine-build" --output "$HOME/stems-nine-edit-1"
~~~

This mode trusts the local build and its interfaces. It hashes the sources, follows the old dependency graph back to each affected client, and withholds the affected interfaces from the new build. It checks Agda's actual rebuild list and reruns the audit. After adding, deleting or renaming modules, omit `--reuse` to obtain a new baseline.

## Scope and credits

Higher-degree constructions in [HigherStems](src/HigherStems) include bracket candidates and selected relations. No classification of the tenth or higher stable stems is claimed.

Based on the Hopf library contributors' v0.3.0 and the Cubical library. Developed with Codex. See the [MIT license](LICENSE) and the original source archive for third-party notices.
