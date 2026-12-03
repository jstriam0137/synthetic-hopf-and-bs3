# Which spheres admit an H-space structure?

If the pointed sphere of natural dimension $d$ admits an H-space structure, then $d$ is 0, 1, 3 or 7. Here an H-space consists of a multiplication $\mu$, paths $\mu(e,x)=x$ and $\mu(x,e)=x$ for every $x$, and equality of those two paths at the distinguished point $e$. The theorem applies to any multiplication satisfying these conditions. [Sphere and H-space statement](project/HopfInvariantOne/Target.agda) · [Public theorem](project/HopfInvariantOne/Continuation/SphericalHopfInvariantOne.agda)

The public declaration `classification` returns the propositional truncation of the four-way disjunction of dimension equalities. A client can also recover the following explicit answer.

```agda
sphere-dimension : (n : ℕ) → HSpace (S₊∙ n) → Listed n
```

`Listed n` is $(n=0)\sqcup((n=1)\sqcup((n=3)\sqcup(n=7)))$. Equality of natural numbers is decidable, so the client tests these four possibilities. If all tests failed, the truncated conclusion would give a contradiction. This is the only use of truncation elimination in that negative branch. [Readback](project/HopfInvariantOne/Continuation/SphericalDimensionReadback.agda) · [External client](client/SphericalDimensionClient.agda)

The four examples come from the real, complex, quaternionic and octonionic multiplications in the finite-grid release. This supplement proves the restriction on dimensions. Its proof also uses the grid multiplication on $S^7$ internally, with its unit transported to the library's standard point. [Four-case release](https://github.com/jstriam0137/synthetic-hopf-and-bs3/releases/tag/v0.1.0) · [Standard-point octonionic witness](project/HopfInvariantOne/Continuation/BelowOctonionicWitness.agda)

## What does the primary obstruction tell us?

Put $m=d+1$. For $d>0$, the Hopf construction on a hypothetical multiplication gives a map $S^{2m-1}\to S^m$. Its cofiber has mod-two classes $u$ in degree $m$ and $v$ in degree $2m$ with $u\smile u=v\ne0$. Thus $\operatorname{Sq}^{m}(u)=v$. Every intermediate square $\operatorname{Sq}^{i}(u)$, with $0<i<m$, lies in a vanishing cohomology group. The Adem relations applied to these same square operations force $m$ to be a power of two. For $d=0$ the arithmetic conclusion holds directly. [Hopf attachment and squares](project/HopfInvariantOne/Geometry/SphereHSpaceMod2.agda) · [Primary reduction](project/HopfInvariantOne/Geometry/PrimaryReduction.agda)

The exponents 0 through 3 give the four stated dimensions. Exponent 4 would give $d=15$. A finite join construction using the actual H-space on $S^7$ supplies a witness in internal degree 17. A hypothetical H-space on $S^{15}$ would make the corresponding differential vanish, contradicting its nonzero image in cobar cohomology. The remaining case has $m=2^{5+k}$ for some $k\geq0$. [Finite join witness](project/HopfInvariantOne/Geometry/FiniteJoinFifteenExclusion.agda) · [Dimension-fifteen contradiction](project/HopfInvariantOne/Geometry/FifteenFromFiniteWitness.agda) · [Assembly by exponent](project/HopfInvariantOne/Comparison/ClassificationFromHigherDyadicExclusion.agda)

## What excludes every larger power of two?

Fix $k$ and a hypothetical H-space of dimension $2^{5+k}-1$. The argument uses a finite portion of a sphere tower and a comparison with the normalized Milnor cobar complex. In this complex $h_j$ denotes the named class of filtration one and internal degree $2^j$. At positions $0\leq r\leq k+1$, let $v_r$ denote the compared differential value and set $c_r=h_0h_{3+r}^2$. Both belong to the target of filtration three and internal degree $1+2^{4+r}$. [Target groups and products](project/HopfInvariantOne/Algebra/WangBigradedOperations.agda) · [Compared values](project/HopfInvariantOne/Geometry/WangCommonForwardValues.agda)

The induction proves $v_r=c_r$ throughout this finite range.

1. **Base.** A cutoff comparison transports the finite reference calculation using $S^7$ to the start of the chosen range. It gives $v_0=h_0h_3^2$ in bidegree $(3,17)$. [Cutoff comparison](project/HopfInvariantOne/Continuation/WangCutoffBase.agda) · [Base in each range](project/HopfInvariantOne/Continuation/WangCommonBase.agda)
2. **Step.** Suppose $v_r=c_r$. The algebraic calculation says that $v_{r+1}$ is merely either zero or $c_{r+1}$. To rule out zero, the geometric argument takes lifts of the relevant sphere cycles. A vanishing successor would force a zero evaluation. The comparison evaluates on the same closed bar cycle, where the character of $h_0h_{3+r}^2h_{5+r}$ takes the value one. This contradiction removes the zero alternative. Since the target group is a set, equality to $c_{r+1}$ is a proposition and the merely given alternatives suffice. [Algebraic alternatives](project/HopfInvariantOne/Algebra/WangThirdLine.agda) · [Detecting bar cycle](project/HopfInvariantOne/Continuation/WangQuarticBarCycle.agda) · [Comparison on the lift](project/HopfInvariantOne/Continuation/WangSphericalStepAtLift.agda) · [Geometric step](project/HopfInvariantOne/Continuation/WangAdjacentSphericalStep.agda)
3. **Endpoint.** At $r=k+1$, the hypothetical H-space supplies a spherical class whose geometric $d_2$ is zero. Its image under the comparison homomorphism is $v_{k+1}$, so $v_{k+1}=0$. The induction identifies that same value with $c_{k+1}$, while the algebra proves $c_{k+1}\ne0$. This gives the contradiction for arbitrary $k$. [Geometric vanishing](project/HopfInvariantOne/Geometry/FiniteDyadicTargetValue.agda) · [Cobar nonvanishing](project/HopfInvariantOne/Algebra/WangCobarTargets.agda) · [Induction and contradiction](project/HopfInvariantOne/Continuation/WangOneSidedObstruction.agda)

The induction is first carried out for a fixed tower continuation and comparison. The constructions supply these choices merely. At the point where they are eliminated the goal is the empty proposition, so the final theorem takes only the dimension and the H-space structure. [Final assembly](project/HopfInvariantOne/Continuation/SphericalHopfInvariantOne.agda)

## Classical context

Adams states the restriction on H-space spheres as part (a) of Theorem 1.1.1 in his 1960 paper. Wang's 1967 proof obtains the decisive differential by induction using low-filtration calculations for the mod-two Steenrod algebra. The finite comparison and induction above give the corresponding argument used by this Agda development. [Adams, *On the non-existence of elements of Hopf invariant one*](https://www.maths.ed.ac.uk/~v1ranick/papers/adams1.pdf) · [Wang, *On the cohomology of the mod-2 Steenrod algebra and the non-existence of elements of Hopf invariant one*](https://doi.org/10.1215/ijm/1256054570)
