# The first two stable stems in Rocq

[Public theorems](LowStems.v) · [Independent client](CheckLowStems.v) · [Build and audit](check.py)

The group `cyclic_two` is ℤ/2, realized on Booleans with exclusive or. Its zero is `false` and its generator is `true`. Write η₂ for the complex Hopf map S³ → S² and ηₙ₊₁ for the suspension of ηₙ. The two families start at k = 0.

| Isomorphism from ℤ/2 | Target | Image of one | Marking |
|---|---|---|---|
| `first_stem k` | πₙ₊₁(Sⁿ), n = k + 3 | ηₙ | `first_stem_one` |
| `second_stem k` | πₙ₊₂(Sⁿ), n = k + 4 | ηₙ ∘ ηₙ₊₁ | `second_stem_one` |
| `pi4_s2` | π₄(S²) | η₂ ∘ η₃ | `pi4_s2_one` |
| `pi4_s3` | π₄(S³) | η₃ | `pi4_s3_one` |
| `pi5_s2` | π₅(S²) | η₂ ∘ η₃ ∘ η₄ | `pi5_s2_one` |
| `pi5_s3` | π₅(S³) | η₃ ∘ η₄ | `pi5_s3_one` |
| `pi6_s4` | π₆(S⁴) | suspension of η₃ ∘ η₄ | `pi6_s4_one` |

The formulas in the table use the suspended fundamental class as source generator. The formal markings are iterated suspensions. `suspended_eta_map` and `eta_square_map` expand the initial classes into maps. The families `stable_eta k` and `stable_eta_square k` represent ηₖ₊₃ and ηₖ₊₄ ∘ ηₖ₊₅ respectively. The equations `stable_eta_step` and `stable_eta_square_step` express compatibility with every further suspension. The client also checks nonvanishing and specializes the two families to the seven-sphere.

## Proof

1. [HopfClasses](HopfClasses.v) uses the circle fibres to make the Hopf projection an isomorphism on homotopy groups in degrees at least three. In degree three it sends the chosen integral generator to η₂. The suspension kernel and the nullity of twice the suspension leave at most two classes in π₄(S³).
2. [WhiteheadParity](WhiteheadParity.v) distinguishes the two classes. On the join of two circles the Whitehead word is a difference of two multiplication defects. A defect lifts through the Hopf fibration. Interchanging the circles preserves every ℤ/2-valued character on the fundamental class, so the two contributions cancel. This proves evenness of the Whitehead coefficient without fixing a sign.
3. [JamesComparison](JamesComparison.v) constructs a section of the second James comparison on 4-truncations and checks its value on single letters. Excision lifts the kernel on π₄ to the folded James boundary. The bottom inclusion is onto on π₄ because the Whitehead square in π₃(S²) has infinite order.
4. [SecondStem](SecondStem.v) uses the quaternionic action on S². The part of a loop lifting to S³ commutes with every other loop. Removing those parts from the commutator factors the folded boundary through the Whitehead square. By [SphereMaps](SphereMaps.v) that square is merely homotopic to the Hopf map after an even power map of S³. It therefore kills π₄(S³). Together these arguments prove that suspension π₄(S²) → π₅(S³) is an isomorphism. Its marked value is η₃ ∘ η₄.
5. [StableSuspension](StableSuspension.v) uses the H-space structure of S³ to include the critical suspension π₅(S³) → π₆(S⁴). Freudenthal then gives the two stable families.

## Replay

The [BS³ core archive](../../rocq/bs3-rocq-source.zip) and [Thom sources](../rocq-thom/README.md) are included. Use Linux or WSL with Python 3.11 or later and an active opam switch with Rocq 9.0.1 and OCaml 4.14.2. Run these commands from this directory, choosing unused output directories. If you have already completed the Thom build, set BUILD to its absolute path and skip the first Python command.

```sh
BUILD="$HOME/bs3-thom-build"
python3 -B ../rocq-thom/build.py ../../rocq/bs3-rocq-source.zip "$BUILD"
python3 -B check.py "$BUILD/replay/build/source" "$BUILD/downstream" \
  "$HOME/bs3-low-stems-check" --recursive
```

The driver verifies all 1,048 dependency source and object pairs. With the original object hashes it can also run the shorter individual checks by omitting `--recursive`. If a fresh build changes binary hashes, the source inventory must still match and recursive checking is required. The driver produces `summary.json` and `evidence.zip` with commands, sources, logs, assumption reports and checksums.

The [recorded run](receipt.json) used the exact pinned objects. All eight files compiled and passed individual kernel checks. The additional recursive check covered all 196 modules in the imported closure, including 188 dependencies. The 24 assumption reports use only the existing HoTT foundations. The measured commands took 72.73 seconds in total, including 60.85 seconds for recursive checking, with peak process RSS of 442,244 KiB. These timings exclude the prior BS³ and Thom builds.
