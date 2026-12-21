# Reading and checking the main results

[Summary.agda](Summary.agda) uses only imports from the Cubical library. Its three records state the results. [Verification.agda](Verification.agda) constructs a value of each record from the proofs in this repository. Checking both files links every field to its proof.

| Record | Value | Contents |
|---|---|---|
| `Geometry` | `geometry` | H-spaces on S⁰, S¹, S³ and S⁷, exclusion of other dimensions, a connected BS³ with pointed loop equivalence, and a pointed map S¹⁵ → S⁸ with fibre S⁷ |
| `StableStems` | `stable` | πₙ₊ₛ(Sⁿ) for 0 ≤ s ≤ 13 and n = s + 2 + k, for all natural numbers k |
| `Unstable` | `unstable` | The diagonal, the higher groups of the circle, every remaining entry through s = 13 and π₁₆(S²) |

The Hopf invariant one result is stated in its H-space formulation. For Taylor's theorem on equations see the [separate entry point](taylor/README.md). The [stem guide](stable-stems/README.md) gives marked generators and the [new tables](stable-stems/through-thirteen/UNSTABLE.md) describe the last two complete diagonals. The [bounds for stem fourteen](stable-stems/through-thirteen/FOURTEEN.md) are separate from the group statements.

In the Agda notation `π'Gr j` has degree j + 1. In a field such as `fourteen-three`, the first number is the actual degree and the second is the sphere dimension. The symbols `C m`, `K` and `P` stand for ℤ/m, (ℤ/2)² and (ℤ/2)³. The second stable stem now uses the same `Stable 2 k` notation as the other stems.

## Explicit equivalences

All 32 formerly truncated group statements now have explicit equivalences. The [simultaneous choice](stable-stems/through-thirteen/src/RimProjection.agda) supplies 29 of them, including stable degrees nine and eleven. [TenthUnstable](stable-stems/through-thirteen/src/TenthUnstable.agda) supplies the other three. This removes propositional truncation from the final group statements. It makes no claim that every auxiliary witness or system of generators is canonical.

The stable record covers 14 families. The unstable record gives the diagonal, the higher groups of the circle, a splitting of π₁₅(S⁴) and 92 individual low-dimensional groups. The latter consist of all pairs with 1 ≤ s ≤ 13 and 2 ≤ n ≤ s + 1, plus π₁₆(S²). Contractibility gives the trivial groups.

## Reproduce the check

Use the full repository on Linux or WSL with the [pinned compiler](TOOLCHAINS.md#cubical-agda) and Python 3.11 or later. Run the [stem build through thirteen](stable-stems/README.md#reproduce-the-stem-calculation) and the [Taylor build](taylor/README.md#verification-and-replay) first. Taylor's build supplies the Hopf invariant one dependencies. The summary uses no theorem about equational theories.

From the repository root, use a fresh output directory and set `AGDA_RUNTIME` to the directory containing the pinned `agda` executable and `data/`.

~~~sh
python3 -B check_summary.py --runtime "$AGDA_RUNTIME" \
  --stems "$HOME/stems-eleven-build" --thirteen "$HOME/stems-thirteen-build" \
  --taylor "$HOME/taylor-build" \
  --output "$HOME/summary-build"
~~~

The [checker](check_summary.py) combines copies of the dependencies, rejects conflicting sources and checks the combined source inventory and compiler digest. It reuses interfaces from the verified through-eleven, through-thirteen and Taylor builds and checks both root files from source with `--safe`. It also checks the dependency graph of the statement file for project imports. Use freshly built dependencies for a replay from scratch. Logs, dependency graphs and a receipt stay in the output directory.

| [Recorded check](summary-receipt.json) | Elapsed seconds | Peak RSS (GiB) | Dependency nodes |
|---|---:|---:|---:|
| Summary | 1.157 | 0.44 | 221 |
| Verification | 61.216 | 19.57 | 6,137 |

These measurements exclude dependency builds and file staging. The standalone stem download omits the root files and has its own [replay instructions](stable-stems/through-thirteen/README.md#replay).
