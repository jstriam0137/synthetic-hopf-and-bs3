# Degrees twelve and thirteen in safe Cubical Agda

[Tables and suspension maps](UNSTABLE.md) · [Partial results in degree fourteen](FOURTEEN.md) · [Entry point](src/ThroughThirteen.agda) · [Full import](src/AllThroughThirteen.agda)

## Explicit group equivalences

The earlier calculations gave some group equivalences under propositional truncation. An inhabitant of $\lVert A\simeq B\rVert_1$ alone does not supply a function that sends a chosen generator to a homotopy class. Here the geometric construction provides the necessary choices.

[RimProjection.complete](src/RimProjection.agda) produces the entire record [ChosenCharts.All](src/ChosenCharts.agda). The projection of a Toda class is detected at the second James stage and survives eight further suspensions. [OneChoice](src/OneChoice.agda) propagates the resulting choice to 29 earlier statements, including the stable charts in degrees nine and eleven. The remaining three formerly truncated fields use [TenthUnstable](src/TenthUnstable.agda). The same record also supplies [StemComplete.coordinates](src/StemComplete.agda) for the low groups in degree twelve.

These are explicit group maps with inverses. This assertion concerns the final group statements. Intermediate arguments may still use propositional truncation and the chosen charts need not be unique.

## The twelfth stable stem

[TwelfthStable](src/TwelfthStable.agda) and [StemComplete](src/StemComplete.agda) prove vanishing throughout the stable range. [TwelfthSection](src/TwelfthSection.agda) treats the corresponding section of the sphere spectrum. The unstable calculations include an order-240 group on the six-sphere and vanishing on the next three spheres. The [table](UNSTABLE.md) lists the exceptions and generators.

## The thirteenth stable stem

[ThirteenComplete](src/ThirteenComplete.agda) gives explicit group equivalences for every natural number $k$.

$$
\mathbb Z/3 \simeq \pi_{28+k}(S^{15+k}),
\qquad
\mathbb Z/3 \simeq \pi_{13}(\tau_{\le 13+k}\mathbb S).
$$

The proofs `marked` and `in-spectrum` identify the image of $1$ with the corresponding image of $\alpha_1\beta_1$. Neither equivalence is propositionally truncated. [ThirteenSpectrum](src/ThirteenSpectrum.agda) compares the two left actions on the entire tenth stem in the section through degree thirteen. In particular, $\nu\beta_1=\alpha_1\beta_1$ there.

## How the binary part disappears

1. **James invariant on $S^5$.** [JamesEighteen](src/JamesEighteen.agda) extends the comparison through cohomological degree 19. [BinaryObstruction](src/BinaryObstruction.agda) uses the old 256-fold lift, the exponent bound 24 for the vertical kernel and the absence of 2-torsion in the comparison obstruction. This gives integral exactness at $\pi_{18}(S^5)$ and shows that every double desuspends.
2. **The nonzero James value.** The boundary out of $\pi_{18}(S^9)$ has at least eight distinct values by [JamesEightBoundaries](src/JamesEightBoundaries.agda). Its source has order sixteen. [JamesCube](src/JamesCube.agda) realizes the nonzero class $\nu^3$ as the James invariant of a stably trivial class. Tripling the lift preserves the invariant and kills its stabilization by [ThirteenRightNu](src/ThirteenRightNu.agda). [BoundaryLine](src/BoundaryLine.agda) and [JamesLineTransfer](src/JamesLineTransfer.agda) show that subtracting such a lift suffices in every case. Thus [JamesSurjectivity](src/JamesSurjectivity.agda) proves that stabilization from $\pi_{17}(S^4)$ is onto, without a scalar factor.
3. **James invariant on $S^3$.** [ThirteenJamesKernel](src/ThirteenJamesKernel.agda) finds sixteen distinct binary boundary values out of the 32-element 2-primary subgroup of $\pi_{16}(S^5)$. [JamesMuLift](src/JamesMuLift.agda) realizes the remaining nonzero possibility by a stably trivial class. Separately, [JamesMuPoint](src/JamesMuPoint.agda) specifies an involution in $\pi_{16}(S^3)$ killed by double suspension, with this same nonzero James invariant independently of the Moore witness.
4. **Halving.** When the James invariant is zero, [JamesSixteenDescent](src/JamesSixteenDescent.agda) shows that the residual image in the cone admits halves within that image. [HalvingBoundary](src/HalvingBoundary.agda) iterates this seven times and applies the earlier exponent 128. Multiplication by 63 reduces the general case to the binary one, and coprimality with 128 removes that factor.
5. **Conclusion.** The earlier Hopf-fibration comparison from $S^4$ to $S^3$ now kills the bottom inclusion throughout stem thirteen. [ThirteenOnto](src/ThirteenOnto.agda) deduces that left multiplication by $\nu$ from stem ten is surjective. Together with the nonvanishing of $\alpha_1\beta_1$ this gives the marked classification.

[RimBinarySize](src/RimBinarySize.agda) separately bounds the size of finite families of distinct elements in $\pi_{16}$ of the fibre of $S^4\to J_2(S^4)$ by 512, before taking multiples. This estimate is independent of the argument for the stable group.


## Replay

Start with the verified through-eleven output and the same Agda executable. The [checker](replay.py) compares the compiler digest, the through-eleven module hashes and the [new source manifest](sources.json). It uses the trusted interfaces from the earlier build. Use fresh output directories on Linux or WSL. From the directory containing this guide run

~~~sh
python3 -B replay.py --runtime "$AGDA_RUNTIME" \
  --base "$HOME/stems-eleven-build" --output "$HOME/stems-thirteen-build" --full
~~~

The default stage checks all dependencies of the two new diagonals, the choices for earlier groups and the bounds in degree fourteen. The optional `--full` stage reuses those interfaces to check the remaining estimates and independent results. It adds no assumptions to the main calculation. The [receipt](receipt.json) records the two stages separately. The base build is excluded from both measurements.

## Recorded build

| Stage | Newly checked modules | Time (s) | Peak RSS (GiB) | Cumulative allocation (GiB) |
| --- | ---: | ---: | ---: | ---: |
| ThroughThirteen | 555 | 204.58 | 12.71 | 561.45 |
| AllThroughThirteen | 66 | 47.30 | 13.37 | 104.17 |

The two stages ran consecutively, starting with no interfaces for the extension. The second row is the additional cost of checking the optional proofs in a second Agda process. Each measurement comes from one run. The trusted earlier builds retain upstream warnings.
