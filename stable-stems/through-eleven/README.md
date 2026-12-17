# Stable stems ten and eleven in Cubical Agda

[Unstable groups](UNSTABLE.md) · [Proof guide](PROOFS.md) · [Checking cost](PERFORMANCE.md) · [Verification record](receipt.json)

The [entry module](src/HigherStems.agda) gives the two stable calculations, the corresponding unstable groups and all twelve groups of the [truncated sphere spectrum](src/SphereThroughEleven.agda) in degrees 0 through 11. The stable range here starts at S¹² for stem ten and S¹³ for stem eleven.

| Stem | Stable group | Image of 1 | Agda chart |
|---|---|---|---|
| 10 | ℤ/6 | μη + β₁ | [`Ten.stable k`](src/TenthComplete.agda) |
| 11 | ℤ/504 | d + E⁸x(w) + t | [`Eleven.Stable.marked k d w`](src/ElevenComplete.agda) |

Here k counts suspensions from the first stable sphere. Products denote composition, with the right factor applied first. A chart is a group equivalence from the displayed group to the homotopy group. A marked chart also identifies the images of the indicated generators.

## The generators

In degree ten, the null products νσ = σν = 0 remove the ambiguity in μη and in the bracket ⟨16ν, 16ν, 16ν⟩. The latter has the single value β₁. The chart takes 3 to μη and 4 to β₁. It requires no choice of Moore representative.

In degree eleven, choose a member d of ⟨225σ, 16, 9ν⟩ and a corrected lift w in the cubic James calculation. The construction proves the existence of each under propositional truncation. For **every** such pair the following [residues](src/ElevenCoordinates.agda) hold in the chart modulo 504.

| Residue | Element | Order | Declaration in `ElevenCoordinates.At d w` |
|---|---|---|---|
| 441 | d | 8 | `at-two` |
| 280 | E⁸x(w), from π₁₆(S⁵) | 9 | `at-three` |
| 288 | t, the projective obstruction at seven | 7 | `at-seven` |
| 378 | 2d, independent of d | 4 | `double` |
| 252 | 4d = μη² | 2 | `half` |

The classes x(w) and u(w) satisfy 3x(w) = E²u(w), where u(w) generates the 3-primary subgroup of π₁₄(S³). The [proof guide](PROOFS.md) explains how to distinguish a cyclic group of order nine from a product of two groups of order three.

## Using the statements

~~~agda
import HigherStems as H

module S = H.Spectrum
module A = H.UnstableTen
module B = H.UnstableEleven

stem-ten    = H.Ten.stable 0
stem-eleven = H.Eleven.Stable.cyclic 0
low-three   = A.thirteen-three
fourteen    = B.fourteen-three
fifteen     = B.fifteen-four
hopf-image  = H.UnstableTwelve.fourteen-two
critical    = B.Critical.coordinates
~~~

* `stem-eleven` gives the **mere existence** of an equivalence with ℤ/504. To use the map on elements, take `H.Eleven.Stable.marked 0 d w`. The two inputs have types `H.Eleven.Candidate` and `H.Eleven.Root`. Their truncated witnesses are `H.Eleven.exists` and `H.Eleven.roots`.
* `S.section` is the sphere spectrum truncated at 11. Its charts include `S.tenth`, `S.eleventh d w` and the truncated `S.cyclic`. The maps `H.Ten.compare` and `H.Eleven.compare` compare the sphere and spectrum charts at every further suspension.
* `S.eta-action` sends (i,j,k) in the ninth-stem basis (ν³, ση², μ) to 3k modulo 6. The statements `S.bracket` and `S.mu-eta-square` read β₁ and μη² at residues 4 and 252.
* `critical` gives (H/2,E) on π₂₃(S¹²) without either choice. The second coordinate is the stable group itself. The [numerical chart](src/CriticalTwelve.agda) uses d and w to identify it with ℤ/504.

## Replay

From the repository root, follow the [build instructions through degree nine](../README.md#reproduce-the-stem-calculation). For the standalone download use its top-level instructions instead. In either case keep the original base ZIP and the verified through-nine output. On Linux or WSL, set `AGDA_RUNTIME` to the directory containing the pinned Agda executable and its data directory.

~~~sh
python3 -B stable-stems/through-eleven/replay.py --runtime "$AGDA_RUNTIME" \
  --package "$HOME/stable-stems-source.zip" --base "$HOME/stems-nine-build" \
  --output "$HOME/stems-eleven-build"
~~~

The checker stages a private copy in a new output directory. It verifies the compiler, primitive and source inventories, checks every extension module from source, then checks a second import with cached interfaces. It audits the combined dependency graph and writes `receipt.json`. To verify a local edit, rerun with a fresh output directory and compare the resulting receipt. No new interface file is written into the checkout.
