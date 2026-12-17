# Reading and checking the main results

[Summary.agda](Summary.agda) uses only imports from the Cubical library. Its three records state the results. [Verification.agda](Verification.agda) constructs a value of each record from the proofs in this repository. Checking both files links every field to its proof.

| Record | Value | Contents |
|---|---|---|
| `Geometry` | `geometry` | H-spaces on S⁰, S¹, S³ and S⁷, exclusion of other dimensions, a connected BS³ with pointed loop equivalence, and a pointed map S¹⁵ → S⁸ with fibre S⁷ |
| `StableStems` | `stable` | πₙ₊ₛ(Sⁿ) for 0 ≤ s ≤ 11 and n = s + 2 + k, for all natural numbers k |
| `Unstable` | `unstable` | The diagonal, the higher groups of the circle, every remaining entry through s = 11 and π₁₄(S²) |

The Hopf invariant one result is stated in its H-space formulation. For Taylor's theorem on equations see the [separate entry point](taylor/README.md). The [stem guide](stable-stems/README.md) gives marked generators and the [tables](stable-stems/through-eleven/UNSTABLE.md) give the group decompositions.

In the Agda notation `π'Gr j` has degree j + 1. In a field such as `fourteen-three`, the first number is the actual degree and the second is the sphere dimension. The symbols `C m`, `K` and `P` stand for ℤ/m, (ℤ/2)² and (ℤ/2)³. The notation `∥ GroupEquiv A B ∥₁` expresses mere existence of a group isomorphism. The choice of an isomorphism can depend on representatives.

## Reproduce the check

Use the full repository on Linux or WSL with the [pinned compiler](TOOLCHAINS.md#cubical-agda) and Python 3.11 or later. Run the [stem build through eleven](stable-stems/README.md#reproduce-the-stem-calculation) and the [Taylor build](taylor/README.md#verification-and-replay) first. Taylor's build supplies the Hopf invariant one dependencies. The summary uses no theorem about equational theories.

From the repository root, use a fresh output directory and set `AGDA_RUNTIME` to the directory containing the pinned `agda` executable and `data/`.

~~~sh
python3 -B check_summary.py --runtime "$AGDA_RUNTIME" \
  --stems "$HOME/stems-eleven-build" --taylor "$HOME/taylor-build" \
  --output "$HOME/summary-build"
~~~

The [checker](check_summary.py) combines copies of the dependencies, rejects conflicting sources and checks the combined source inventory and compiler digest. It reuses interfaces from the two trusted builds and checks both root files from source with `--safe`. It also checks the dependency graph of the statement file for project imports. Use freshly built dependencies for a replay from scratch. Logs, dependency graphs and a receipt stay in the output directory.

| [Recorded check](summary-receipt.json) | Elapsed seconds | Peak RSS (GiB) | Dependency nodes |
|---|---:|---:|---:|
| Summary | 1.065 | 0.41 | 221 |
| Verification | 55.615 | 17.77 | 5,668 |

These measurements exclude dependency builds and file staging. The standalone stem download omits the root files and has its own [replay instructions](stable-stems/through-eleven/README.md#replay).
