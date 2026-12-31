# Taylor’s theorem on equational theories of spheres

[Public theorems](SphereLaws.agda) · [Whitehead square](SquareOrder.agda) · [Bidegrees](WhiteheadDegrees.agda) · [Degree parity](TaylorSphere.agda) · [Equational theories](Taylor.agda) · [Verification](receipt.json)

For n outside {0, 1, 3, 7}, any system of finitary equations satisfied up to homotopy on Sⁿ has a two-element model in which each operation is a projection or the constant false. This proves the sphere case of Walter Taylor’s [*Spaces and equations*](https://doi.org/10.4064/fm-164-3-193-240), *Fundamenta Mathematicae* **164** (2000), 193–240. See Theorem 1 and §§8–9 in the [author’s version](https://spot.colorado.edu/~wtaylor/main.pdf#page=45).

Taylor calls a theory **undemanding** if it admits a model on some set with at least two elements using only projections and constants. Here the proof gives the model explicitly. It uses a single constant across all arities, including nullary symbols.

## Statements

The entry point is `SphereLaws.Equations.System`. Specify the arity of each operation symbol, a family of variable contexts indexed by the equations, and the two terms in each equation. All data may be small types. The family of equations can be infinite. Each equation can have its own mere proof of validity, with no simultaneous choice of homotopies.

| Declaration | Conclusion |
|---|---|
| `taylor` | Outside the four dimensions, any model on Sⁿ yields explicit selectors and proofs of all equations on Bool. |
| `dichotomy` | For any dimension, obtain either a proof of n = 0, 1, 3 or 7, or the two-element model. The alternatives may overlap. |
| `demanding` | If no such two-element model exists, a sphere carrying the operations has one of the four dimensions. |
| `transfer` | With decidable equality of variable names, the very same selectors yield a model on every pointed small type. The carrier needs no equality test. |

The discrete variable condition applies only to the last row. Finite lists of distinct variable names and the usual natural-number contexts meet it. A pointed carrier supplies the value for constants. The theorem does not assert that every demanding theory has a model in all four exceptional dimensions.

## The geometric argument

For a binary operation h on Sⁿ let a and b be the degrees of its two restrictions at the standard point. No unit laws or pointedness are assumed. The proof follows the [Whitehead-product argument for maps of prescribed bidegree](https://mathoverflow.net/questions/224768/product-like-structures-on-spheres). It uses the project’s existing H-space theorem and the Hopf invariant of a Whitehead square. It does not need a theorem about arbitrary maps of odd Hopf invariant.

1. For n ≥ 2, [WhiteheadDegrees.On.annihilates](WhiteheadDegrees.agda) proves **ab [ιₙ,ιₙ] = 0**. Each restriction is merely a suspension by degree classification. The square traced by h on a pair of loops contracts the folded attaching map after precomposition with the join of the desuspended maps. Simple connectivity aligns their basepoint paths. The join has degree ab by `JoinDegree.product`, so precomposition acts by that integer.
2. In even dimension, [EvenSquare.On.infinite](SquareOrder.agda) applies the additive Hopf invariant. The absolute invariant of the square is two, so ab must be zero.
3. In odd dimension at least three, [OddSquare.On.twice](SquareOrder.agda) uses a swap with both join factors reflected. This leaves the folded map invariant and reverses the orientation of its source, so twice the square vanishes. An odd product ab can annihilate it only if the square itself vanishes.
4. [FoldExtension.On.extend](SquareOrder.agda) extends the wedge fold across the product using its cofiber model. The restriction homotopy along the wedge gluing path gives the coherence between the two unit laws. Consequently [Bidegree.odd-axes](SphereLaws.agda) gives mere existence of an H-space whenever both degrees are odd and n ≥ 2.
5. The [verified H-space classification](../grid/hopf-invariant-one/project/HopfInvariantOne/Continuation/SphericalHopfInvariantOne.agda) now rules out two odd degrees away from 0, 1, 3 and 7. The cases n = 0 and n = 1 are handled directly as exceptional dimensions.

## From binary operations to equations

For a unary map write p for degree modulo two and let e be the standard point. [TaylorSphere.OnSphere.diagonal-degree](TaylorSphere.agda) proves that the diagonal of h has integer degree a + b. Projecting the sum of the two axes to each factor identifies it with the diagonal. Connectedness permits this argument for unpointed operations.

For any unary map u this gives the formula in 𝔽₂

> p(t ↦ h(u(t),t)) = p(x ↦ h(x,e)) p(u) + p(y ↦ h(e,y)).

If the first coefficient is one, the second is zero and the answer is p(u). Otherwise we can discard the first input. In [Reduction.substitution](Taylor.agda), the second argument t carries all the remaining inputs of a finitary operation, each depending on t. Connectedness permits changing their values at e to the fixed basepoint. This eliminates one input at a time.

Given a Boolean assignment to the variables, interpret true by the identity of the sphere and false by the constant at e. Applying p after evaluating a term gives its value in the Boolean model. Homotopic terms therefore give identical Boolean operations. For discrete variable contexts, `Theory.Readback` identifies the same variable or constant on both sides, so the equation holds on every pointed type.

An independent example, `no-commutative-idempotent`, excludes the combination of homotopy commutativity and homotopy idempotence on every positive-dimensional sphere. The first law forces even diagonal degree and the second forces degree one.

## Verification and replay

From the repository root on Linux or WSL, use Python 3.11 or later. To check source hashes alone, run

```sh
python3 -B taylor/replay.py --verify-sources
```

For the Agda proof, [set up the pinned runtime](../grid/hopf-invariant-one/TOOLCHAIN.md). Set `AGDA_RUNTIME` to the directory containing `agda` and `data/`. Choose a fresh output directory on a native Linux filesystem.

```sh
python3 -B taylor/replay.py "$HOME/taylor-build" --runtime "$AGDA_RUNTIME" --heap=22016
```

This command checks the whole dependency graph from source and may take several hours. The 22,016 MiB heap cap above leaves room for the last stages. The default of 15,360 MiB can run out near the end of a clean build. Reserve additional memory for the process and operating system. To recheck the supplement over a trusted previous build, use a second output directory.

```sh
python3 -B taylor/replay.py "$HOME/taylor-repeat" --runtime "$AGDA_RUNTIME" \
  --reuse "$HOME/taylor-build"
```

The [driver](replay.py) stages the five local proofs and their dependencies from this checkout. It combines the [H-space theorem](../grid/hopf-invariant-one/README.md), [shared grid](../grid/shared/README.md) and selected sources from the [stable stem layout](../stable-stems/release.json). No separate release archive is needed. It verifies source and library hashes, the compiler digest and the resulting dependency inventory, including the imported compiler primitives. Each successful Agda run produces a graph, a log, a source manifest and a receipt. The source-only command checks the input pool and library flags. It does not invoke Agda.

The [release check](receipt.json) used safe Cubical Agda with trusted, matching dependency interfaces. It rebuilt all five Taylor modules, eight imported project modules, two H-space classification modules and 19 primitive modules. The 3,151-module dependency graph had the same source hashes as the earlier verification. The five Taylor modules had no warnings. The receipt counts the inherited warnings separately.

| Incremental measurement | Release check |
|---|---:|
| Agda wall time | 29.245 s |
| Peak process RSS | 10.78 GiB |
| Maximum GHC residency | 7.09 GiB |
| Heap allocation | 64.48 GiB |
| Five new interfaces | 1,261,497 bytes |

These figures cover Agda checking with cached dependencies. No complete cold timing is claimed for Taylor's theorem.

The supplement uses the [repository license](../LICENSE). The imported libraries retain their own [notices](../NOTICE.md).
