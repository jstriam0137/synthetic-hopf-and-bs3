# Stem fourteen remains open

[StemUpper](src/StemUpper.agda) exports the unconditional bounds. [FourteenthCriterion](src/FourteenthCriterion.agda) records precisely what would suffice for the full group. The [table](UNSTABLE.md) includes the exact calculation on the two-sphere.

## How far does a stable class desuspend?

Write $G=\pi_{14}^S$ and $I_n=\operatorname{im}(\pi_{n+14}(S^n)\to G)$. Let $\overline I_5$ denote the image of $I_5$ in $G/2G$. [FourteenthUpper](src/FourteenthUpper.agda) proves
$$
6G\subseteq I_5=I_6,\qquad
|3G|\le 4|I_5|,\qquad |G/2G|\le 4|\overline I_5|.
$$

The inequalities abbreviate constructive statements. Given an `ImageBound` of $m$ on the relevant image from $S^5$, `triples-from-five` and `residues-from-five` give a bound of $2(2m)$ on the left. No finiteness assumption on $G$ is needed. The equality $I_5=I_6$ concerns stable images only.

1. The octonionic splitting on $S^8$ leaves at most two possibilities modulo $I_7$, represented by zero and $\sigma^2$.
2. On $S^7$, [FourteenthJamesImage](src/FourteenthJamesImage.agda) proves that the James invariant $\pi_{21}(S^7)\to\pi_{21}(S^{13})$ is onto. [FourteenthHopfAxis](src/FourteenthHopfAxis.agda) realizes the $\sigma\eta$ coordinate by $\sigma'\sigma_{14}$, which stabilizes to zero. This removes one coordinate without changing the stable class. When the remaining coordinate vanishes, [FourteenthSixDescent](src/FourteenthSixDescent.agda) gives a desuspension after tripling. This accounts for the second factor of two. Tripling acts as the identity on $G/2G$.
3. On $S^6$, [FourteenthSixComplete](src/FourteenthSixComplete.agda) excludes the $\mu$ coordinate by the James boundary. The remaining coordinates $\nu^3$ and $\sigma\eta^2$ have stably trivial lifts by [FourteenthSixCube](src/FourteenthSixCube.agda) and [FourteenthSixAxis](src/FourteenthSixAxis.agda). Subtracting these lifts puts the class in the kernel treated by [FourteenthFiveDescent](src/FourteenthFiveDescent.agda).

### What is still needed

[FourteenthCriterion](src/FourteenthCriterion.agda) connects the bounds to the marked generators below. These are sufficient conditions. The hypotheses remain open.

* If $I_5\subseteq 2G$ (`EvenImage`), `quotient` proves $C_2^2\cong G/2G$.
* If $I_5=0$ (`ZeroImage`), then $6G=0$. If in addition $3x=0$ implies $x=0$ in $G$ (`NoThreeTorsion`), `exponent` gives $2G=0$. Under these two assumptions, `Complete.chart` gives an untruncated equivalence $C_2^2\cong G$. Its first generator is $\sigma^2$ and the second belongs to the fourfold Toda bracket.

## Two independent residues in stem fourteen

Let $G=\pi_{14}^S$. The fourfold Toda bracket $\langle\varepsilon,\nu,\eta,2\rangle$ determines a canonical class $\kappa_2\in G/2G$. [KappaOrbit](src/KappaOrbit.agda) and [KappaMark](src/KappaMark.agda) identify the bracket with the fibre of the quotient map at this class.

[KappaNonzero](src/KappaNonzero.agda) proves $\kappa_2\ne 0$. No value of the bracket has a half. The earlier [indivisibility](src/SigmaIndivisible.agda) and [separation](src/KappaSeparation.agda) theorems give $[\sigma^2]\ne 0$ and $[\sigma^2]\ne\kappa_2$. Together they give a marked injection
$$
C_2\times C_2\hookrightarrow G/2G,\qquad (1,0)\mapsto[\sigma^2],\quad (0,1)\mapsto\kappa_2.
$$
[KappaIndependence](src/KappaIndependence.agda) exports `inclusion`, `injective`, `first` and `second`. [ResiduePlane](src/ResiduePlane.agda) supplies the group argument. Whether these two classes generate the quotient and whether $2G=0$ remain open. No particular lift of $\kappa_2$ to $G$ is chosen here.

### Why the extension is impossible

For a fixed representative of $\varepsilon$ and any compatible defining system, the [extension criterion](src/KappaExtension.agda) identifies $\kappa_2=0$ with the mere existence of a pointed map $v:Y\to S^{18}$ restricting to $\Sigma^8\varepsilon$ on the bottom sphere. The theorem `KappaNonzero.For.no-extension` rules this out for every such system.

1. The four cells of $Y$ occur in dimensions $26,30,32,33$. [KappaComplexCells](src/KappaComplexCells.agda) detects the successive attachments by $Sq^4,Sq^2,Sq^1$. Put $B=C\eta_{18}$ and let $i:S^{18}\to B$ denote the inclusion. [KappaEpsilon](src/KappaEpsilon.agda) identifies $i\Sigma^8\varepsilon$ with $(V\nu_{23})\circ 2$ for a lift $V:S^{23}\to B$ of $\nu_{20}$.
2. Suppose $v$ exists. Extend $\sigma^2$ over the mod-two Moore space $M$ with bottom cell in dimension 32 and call the extension $m$. Form $X=C(i\circ[v,m])$ on $Y\vee M$. The [augmented cone](src/KappaAugmented.agda) retains the three detections, now starting in dimension 27. In particular $Sq^7=Sq^1 Sq^2 Sq^4$ is injective there.
3. For the degree-18 class on $X$, [KappaFirstLayer](src/KappaFirstLayer.agda) lifts $Sq^1,Sq^3,Sq^4,Sq^4 Sq^2,Sq^8$ to the cofiber of its classifying map. The eight relations in internal degrees $2,4,5,7,8,9,10,11$ vanish there. [KappaResolution](src/KappaResolution.agda) checks the required identities with [LayerWords](src/LayerWords.agda). Lifting the relations again yields a tertiary test $T_{11}$ in degree 29. The degree-18 relation forces $Sq^7 T_{11}=0$.
4. To apply injectivity across both connecting maps, [KappaTopSection](src/KappaTopSection.agda) and [KappaTopColumns](src/KappaTopColumns.agda) compare 40 coordinate words in degree 35 with 13 basis words. Only $Sq^{16}$ can contribute a primary ambiguity in degree 34. The Moore summand detects it via $\sigma^2$, while every degree-27 class restricts trivially to that summand. [KappaUpperTest](src/KappaUpperTest.agda) and [KappaSecondLayer](src/KappaSecondLayer.agda) therefore force $T_{11}=0$.
5. On the cone of $V\nu_{23}$, the tenth relation is nonzero by [KappaLowerTest](src/KappaLowerTest.agda). Comparing the original and doubled attaching maps gives a [suspended Moore space](src/DoubleRelative.agda). Only $Sq^1$ on that lifted relation survives in the relative test. It is nonzero, contradicting the preceding vanishing. [KappaRelative](src/KappaRelative.agda), [KappaGeometry](src/KappaGeometry.agda) and [KappaObstruction](src/KappaObstruction.agda) assemble the contradiction.

### The first desuspension

[DeltaWhitehead](src/DeltaWhitehead.agda) proves that $\pi_{22}(S^8)\to G$ is onto. [FourteenthSevenDescent](src/FourteenthSevenDescent.agda) shows that each stable class comes from $\pi_{21}(S^7)$ or differs from such a class by $\sigma^2$. Consequently every double comes from $S^7$.
