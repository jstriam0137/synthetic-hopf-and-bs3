# Reading and checking the main results

[Summary.agda](Summary.agda) states the results using only Cubical library imports. [Verification.agda](Verification.agda) brings the witnesses together. In Cubical Agda, `π'Gr j` uses maps from Sʲ⁺¹. Thus `Stable s k` is πₙ₊ₛ(Sⁿ) at n = s + 2 + k.

| Statement | Witness in Verification | Contents |
|---|---|---|
| `Geometry` | `geometry` | The H-spaces on S⁰, S¹, S³ and S⁷, the classification of H-space spheres, BS³ and the octonionic fibration |
| `StableStems`, `Unstable` | `stable`, `unstable` | Stems 0–13, the higher groups of S¹ and the initial case on S² in stem 14 |
| `StemFourteen` through `StemNineteen` | `fourteen` through `nineteen` | Six full diagonals of explicit equivalences |
| `StemTwenty` | `twenty` | Explicit equivalences on S² through S²¹ and at every stable index |
| `StemTwentyOne` | `twenty-one` | π₂₃(S²) ≅ (ℤ/2)² |

The [construction in stem 20](stable-stems/through-twenty/TWENTY.md) chooses a generator in π₆₆(S⁴⁶). The theorem `twenty-at-one` shows that the uniform stable equivalence at k = 24 sends 1 to this generator.

## Looking up a group

The [computable table](stable-stems/through-twenty/statements/SphereClassification.agda) uses a trivial group, cyclic groups and binary products. Modulus zero means ℤ. For instance, `lookup 20 12` describes π₃₂(S¹²) as the product of ℤ/24 and five copies of ℤ/2. Computing the description requires no choice of generator.

The [assembled certificate](stable-stems/through-twenty/statements/VerifyClassification.agda) exports `sphereEquiv s n` and `stableEquiv s k` through `Verification`. For example, `sphereEquiv 20 12` gives the equivalence for π₃₂(S¹²) and `stableEquiv 20 24` gives the stable equivalence on S⁴⁶.

For proofs uniform in the indices, the following functions take a stem s in `Fin 21` and use **m = n − 1**.

* `certificate s m` gives a group equivalence from the interpretation of the computed description to πₙ₊ₛ(Sⁿ).
* `classify s m` returns the description and its equivalence as a dependent pair.
* `classify-stable s k` gives the equivalence at n = s + 2 + k. The lemma `stableRange` in the table identifies the description there with `stableCode s`.

See the [unstable table](stable-stems/through-twenty/UNSTABLE.md) and the [proof guide](stable-stems/through-twenty/README.md) for invariant factors and the choices in stem 20.

## Check just the statements and the table

Use Linux or WSL with Python 3.11 or later. Set `AGDA_RUNTIME` to the directory containing the [pinned Agda executable](TOOLCHAINS.md#cubical-agda) and its `data/` directory. Unpack [stable-stems-through-twenty.zip](https://github.com/jstriam0137/synthetic-hopf-and-bs3/releases/download/v0.7.0/stable-stems-through-twenty.zip), leave its inner ZIP intact and run the following from the directory containing `Summary.agda`. Use a fresh output directory.

~~~sh
python3 -B check_summary.py --runtime "$AGDA_RUNTIME" \
  --table-only stable-stems-source.zip --output "$HOME/table-build"
~~~

The command checks the compiler and source hashes, extracts only Cubical from the inner ZIP and runs Agda on `Summary` and `SphereClassification`. This includes the computations `π₃₂S¹²` and `twentieth` at the end of the table. The result is recorded in `table.json`. A run with fresh Cubical sources took 35 seconds and 0.77 GiB peak resident memory. The proofs of the individual diagonals remain parameters. The [full build](#reproduce-the-check) verifies their witnesses.

### Use a computed equivalence

Save the following as `ReadTable.agda` in the new `table-build/statements/` directory. The arguments `20 12` mean stem 20 on S¹², exactly as in `lookup 20 12`. Agda supplies the proofs that the stem is less than 21 and the dimension is positive. The symbols `K` and `P` stand for two and three copies of ℤ/2.

~~~agda
{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ReadTable where

open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Summary using (C; K; P; _⊕_; Stable)
open import SphereClassification using (Diagonals; module From)

stable20 : Diagonals → (k : ℕ) → GroupEquiv (C 24) (Stable 20 k)
stable20 d = From.stableEquiv d 20

on-twelve : Diagonals → GroupEquiv ((K ⊕ C 24) ⊕ P) (π'Gr 31 (S₊∙ 12))
on-twelve d = From.sphereEquiv d 20 12
~~~

Check the example from the build directory.

~~~sh
cd "$HOME/table-build"
AGDA_DIR="$PWD/config" XDG_DATA_HOME="$PWD/data" \
  "$AGDA_RUNTIME/agda" --safe --guardedness --no-default-libraries \
    -i statements -i cubical statements/ReadTable.agda +RTS -N1 -A16M -M4096M -RTS
~~~

After the full build, `Verification.stableEquiv 20` and `Verification.sphereEquiv 20 12` supply these two results directly. The example uses `--lossy-unification` to compare the computed group with the displayed product quickly. If you already know the entry, you can also project it directly with `StemTwenty.thirty-two-twelve (Diagonals.twenty d)` after importing `StemTwenty` from `Summary`. The projection checks quickly with just `--safe --cubical --guardedness`.

## Reproduce the check

Use Python 3.11 or later and the [pinned Agda runtime](TOOLCHAINS.md#cubical-agda) on Linux or WSL. Run the [stems through thirteen](stable-stems/README.md#reproduce-the-stem-calculation) with `--full` and the [Taylor build](taylor/README.md#verification-and-replay) first. Taylor supplies the Hopf invariant one dependencies. The summary uses no theorem about equational theories.

Set `AGDA_RUNTIME` to the directory containing `agda` and `data/`. From the repository root, choose a fresh output directory on the Linux filesystem.

~~~sh
python3 -B check_summary.py --runtime "$AGDA_RUNTIME" \
  --stems "$HOME/stems-eleven-build" --thirteen "$HOME/stems-thirteen-build" \
  --taylor "$HOME/taylor-build" --output "$HOME/summary-build"
~~~

The [driver](check_summary.py) calls the [through-twenty replay](stable-stems/through-twenty/replay.py). It checks the compiler, source inventories and earlier build receipts. It stages the extension without compiled interfaces, checks that the statements and computable table depend only on Cubical and Agda, and verifies all selected modules with `--safe`. It reuses interfaces from the specified prerequisite builds. Rebuild those first for a clean reproduction. The default Agda heap limit is 25,000 MiB. Allow additional memory for the process and system.

The [verification record](summary-receipt.json) gives the measured results of the combined run and the hashes of the statement files. The [resource report](stable-stems/through-twenty/METRICS.md) explains the measurements. The replay writes a fresh `receipt.json` only after all batches succeed, including `VerifyClassification`, `VerifyGeometry` and the final `Verification`. It also saves logs and resource measurements in the output directory.
