# A guide to the proofs in stems ten and eleven

Write Aₙ = πₙ₊₁₀(Sⁿ), Bₙ = πₙ₊₁₁(Sⁿ), and G = B₁₃.
The first stable groups used here are A₁₂ and G. Write E for suspension,
wₙ = [ιₙ,ιₙ], Cₘ for a cyclic group of order m, and X[m] for the subgroup
annihilated by m. Products of sphere classes denote composition, with the
right factor applied first. Agda's `π'Gr j` uses maps from Sʲ⁺¹.

A bound k means each finite family merely admits a labelling by k labels,
with equal labels implying equal values. This uses propositional truncation
and needs no decidable equality of homotopy classes. An injection from Cₖ
then gives a chart.

## Stem ten

### The two null products

The equation ν₁₁σ₁₄ = 0 already holds in A₁₁. Its stable consequences
νσ = σν = 0 remove the ambiguity in both of the marks used below.

[`HopfAction`](src/HopfAction.agda) compares rotations parametrized by S³ on S⁷ ∗ S⁷ with their
action on the target of the Hopf projection. Joining with a further S⁷
lets [`ActionCancellation`](src/ActionCancellation.agda) transfer a rotation across a swap and cancel it
with its inverse. The single action gives the quaternionic Hopf class,
and [`ActionProduct`](src/ActionProduct.agda) gives vanishing for the suspended projection.
[`PrimitiveProjection`](src/MarkedNullHopf.agda#L5) shows that this projection generates the cyclic
seventh stem. Thus the vanishing applies to the marked σ as well.
See [`MarkedNullHopf`](src/MarkedNullHopf.agda) for the two stable products.

### Detecting μη and bounding the group

Start with the two marked axes of π₁₂(S³). Postcompose by η₂ and suspend
five times. [`SeventhDetection`](src/SeventhDetection.agda) proves that the resulting map to A₇ is
injective. One ingredient is the mixed James coefficient ±105 in degree
14, which is odd. Another is the calculation of the pullback of a divided
power in [`JamesSixteenCoefficient`](src/JamesSixteenCoefficient.agda), where the proof cancels a factor of two
over the integers before reducing the coefficients.

[`BottomNine`](src/BottomNine.agda) kills the first axis after two more suspensions, using 4ν₉σ₁₂ = 0. Identifying this nonzero kernel
element gives 12σ₉ν₁₆ ≠ 0. On elements of A₇ killed by
two, [`TenthTower`](src/TenthDetection.agda#L5) identifies the kernel of stabilization with the kernel
of E². The other axis survives, and [`EtaShift`](src/EtaShift.agda) identifies its stable value
with μη. The null products make this class independent of the choice of μ.

On A₉, multiplication by nine has image of size at most 16 by
[`NinthPowerImage`](src/TenthAtTwo.agda#L5). Since 24 annihilates A₉, the image is A₉[8].
Three successive nonzero Whitehead kernel classes reduce the bound to
8, then 4, then 2. The surviving μη attains the last bound. The stable
group has exponent dividing six and its subgroup killed by three has
size at most three. [`TenthDetection`](src/TenthDetection.agda) collects the estimates.

### Detecting β₁ by the third James cell

Put α(n) = 16νₙ for n ≥ 5. The stable bracket ⟨α(12), α(15), α(18)⟩
has a unique value β₁ by the null products. To show that it is nonzero,
the proof returns to S⁴. Put J = J₂(S⁴), let i include the bottom sphere,
and let t be the attaching class of the third James cell.

[`MarkedThirdProduct`](src/MarkedThirdProduct.agda) constructs a nonzero product of order three on S³.
Write x₄ for its suspension, and put a = 8(t ∘ ν₁₁). The exact test in
[`ThirdCellTest`](src/ThirdCellTest.agda) gives

    i₍*₎x₄ ≠ 0,       Ex₄ = 0  ⇔  i₍*₎x₄ = a  or  i₍*₎x₄ = 2a.

To kill a, it suffices to find a multiple kt whose coefficient is prime
to three and whose composite with α(11) vanishes. The argument determines
the required divisibility of k without calculating k.

* [`ThirdSquare`](src/ThirdSquare.agda) supplies an order-three class c on S³ with E²c = α(5)
  and z = c ∘ α(6) nonzero. Put y = i ∘ Ec and γ = α(7). Choose values
  u ∈ ⟨y, γ, 3ι₁₀⟩ and v ∈ ⟨y, 3ι₇, γ⟩ with v coming from S⁴.
* In the seventh stem take values L, M, R of the brackets inserting
  degree three before, between or after α(9), α(12). After multiplication
  by 80 the three values are nonzero and satisfy 80M = 80L + 80R.
  In C₃ this forces 80L = 80R = −80M. See [`ThirdSigned`](src/ThirdSigned.agda).
* The two cancellations have different uses. [`ThirdRealization`](src/ThirdRealization.agda) and
  [`ThirdReflect`](src/ThirdAction.agda#L209) show that 80(u + v) dies under J → ΩS⁵. Thus it equals
  kt by [`ThirdCyclic`](src/ThirdCyclic.agda). A shuffle in [`ThirdShuffle`](src/ThirdShuffle.agda) kills its composite
  with α(11).
* In the fibre of i, the boundary of u is three times a lift of Ez
  while the boundary of v is zero. Divisibility of 80(u + v) by three
  would give a class killed by three projecting to E(80z). The reflection
  lemma of [`RimTen`](src/RimTen.agda) would force 80z = 0. This proves 3 ∤ k by
  [`ThirdIndivisible`](src/ThirdAction.agda#L5).

Consequently 16(t ∘ ν₁₁) = 0. Since 3a = 0 as well, [`ThirdAction`](src/ThirdAction.agda) gives
a = 0. Thus Ex₄ ≠ 0. By [`OddOrder`](src/OddOrder.agda) and [`BetaTriple`](src/BetaTriple.agda), every value of the
triple α bracket on S⁵ has order nine. Its double suspension gives the
mark on S⁷, which suspends five times to **−β₁** by [`BetaSeven`](src/BetaSeven.agda).

### The marked equivalence

[`TenthComplete`](src/TenthComplete.agda) identifies C₆ with A₁₂ by sending 1 to μη + β₁, 3 to μη
and 4 to β₁. This chart has no representative parameter. On the spectrum,
[`TenthSpectrumEta`](src/TenthSpectrumEta.agda) sends the ninth-stem vector (i, j, k) to 3k modulo six
by multiplication by η. [`TenthSpectrumBeta`](src/TenthSpectrumBeta.agda) reads the three bracket
inputs as residue 16 in stem three and their unique value as residue 4.

### The low end of the tenth diagonal

The double suspension on A₃ is injective. For a class in its kernel,
[`ThirdDoubleSuspension`](src/ThirdDoubleSuspension.agda) first uses the third James cell and the rim to
show that 128 kills the class. The exponent estimate reduces this to
four. Every involution in the kernel is a fourth multiple, hence zero
by the same estimate. Applying this twice gives injectivity. On the odd
part the bottom classes die on S⁷. Together the estimates give 12A₃ = 0.

Under the chart on A₅ the subgroup killed by twelve is C₄ × C₂ × C₃.
[`TwelveTorsionChart`](src/TwelveTorsionChart.agda) proves that an injection into this subgroup is
surjective once the source has 24 distinct elements. In [`ThirteenThree`](src/ThirteenThree.agda),
the suspension of A₂ contributes four. A lift of the nonzero James value
gives a disjoint translate, and the three translates by the marked
order-three product give all 24. The Hopf fibrations supply the charts
for the two neighbouring groups.

## Stem eleven

### The suspension comparison

[`NineNu`](src/NineNu.agda) shows that w₉ν₁₇ is nonzero and lies outside the image from B₅.
A lift to B₆ must have nonzero James invariant, since vanishing would
allow descent to B₅. There are just two possible invariant values.
Subtracting the lift when necessary permits descent without changing the
stable image. [`ZetaImage`](src/ZetaImage.agda) carries out this correction under truncation.

At S¹², [`TwelveAdem`](src/TwelveReduction.agda#L5) uses Sq⁴Sq⁸ = Sq¹² + Sq¹¹Sq¹ + Sq¹⁰Sq².
On the cofiber of S²³ → S¹² the intermediate groups in degrees 13, 14
and 20 vanish. Hence the degree-twelve mod-two cup square vanishes.
[`TwelveHopf`](src/TwelveHopf.agda) deduces evenness of the integral Hopf invariant.
Together these comparisons give a surjection E⁸ from B₅ onto G with
kernel killed by four. In particular E⁸ induces equivalences on the
subgroups annihilated by any odd integer. See [`ElevenStability`](src/ElevenStability.agda) and
[`ElevenAtTwo`](src/ElevenAtTwo.agda).

### At two, an order-eight bracket

Put σ₂ = 225σ and ν₂ = 9ν, the 2-primary projections. Take a member d
of ⟨σ₂, 16, ν₂⟩ on S¹³. Such a d merely exists. The double
2d is independent of the member, and 8d = 0. To compute 4d,
[`ElevenFactor`](src/ElevenFactor.agda) compares it with the product of a member of ⟨σ₂, 16, η⟩
with η². [`ElevenReversal`](src/ElevenReversal.agda) maps into S³² to reverse the ninth-stem
bracket ⟨η, 2, 8σ₂⟩. Four distinct nonzero values cannot all lie in the
three nonzero places outside the suspended bracket. The intersection,
together with sliding the factor eight, gives **4d = μη²** for every d.

To detect this product take z = η₃η₄μ₅ in B₃. Its stable image is μη².

1. [`PrimaryImage`](src/PrimaryImage.agda) identifies the elements killed by two in ker E² on B₃
   as the composites p ∘ v for v ∈ π₁₄(S⁶), where p is the lower
   quaternionic coordinate of w₄. Two James invariant tests reduce the
   possible equalities with z to a pair of alternatives.
2. For the James invariant H on B₃, [`PrimarySurvival`](src/PrimarySurvival.agda) gives
   E³H(p ∘ v) = E³(η₅ ∘ v) even when v is not a suspension. The argument
   compares the action on products of two suspension units. Three more
   suspensions allow [`PrimaryStable`](src/PrimaryStable.agda) to exclude both alternatives using
   one coordinate of the ninth stem. Thus E²z ≠ 0.
3. The possible exceptional kernel class at S⁶ is w₆ν₁₁². A Toda shuffle
   in [`SixthShuffle`](src/SixthShuffle.agda) and the residue calculation in [`SixthSquare`](src/SixthSquare.agda) express
   it as ν₆ ∘ E²b. By [`SixthExclusion`](src/SixthSquare.agda#L5), a triple suspension from B₃ of
   this form must vanish. Consequently [`ElevenOrderEight`](src/ElevenOrderEight.agda) gives
   ker E¹⁰ = ker E² on B₃. This proves μη² ≠ 0 independently of the
   nonvanishing of w₆ν₁₁² established below.

For the upper bound, lift G[16] to B₅[64]. The James invariant in C₂₄₀
takes at most two values there by [`FourthCyclic`](src/FourthBinary.agda#L5). Its kernel descends to
B₄, where the upper quaternionic coordinate dies after three suspensions.
On B₃, [`StableThird`](src/StableThird.agda) bounds the rescaled stable image by four, counting a
pair of invariants and cancelling four values in one fibre. The rescaling
factors are odd, hence invertible on G[16]. The bound 2 · 4 = 8 shows
that d generates G[16]. Now 16x = 0 implies 8x = 0, and induction reduces
all 2-power torsion to G[8]. See [`ElevenTwoPrimary`](src/ElevenTwoPrimary.agda).

### At three, a cubic lift and an independent order-nine witness

[`ThreeOnThree`](src/ThreeOnThree.agda) gives B₃[3] ≃ C₃ and reduces every 3-power torsion class
there to B₃[3]. The lower and upper estimates both use the circle bundle
over ΩS³. [`ElevenBottom`](src/ElevenBottom.agda) proves that E² detects odd torsion on B₃.

On B₅, the James map formed by ordered triples has values in
π₁₆(S¹³) ≃ C₂₄. The third-cell vanishing from stem ten lets
[`ElevenCubic`](src/ElevenCubic.agda) hit 16ν₁₃. This value is indivisible by three, as is any
lift. Multipliers congruent to one modulo three bring the triple of the
lift into the image from B₃ and remove the extraneous torsion. Each
corrected lift w in [`ElevenPrimary`](src/ElevenPrimary.agda) supplies x = x(w) and u = u(w) with

    9x = 0,       3x = E²u,       x ∉ 3B₅.

Indivisibility alone does not distinguish C₉ from C₃ × C₃. To settle the
extension, choose a suitable order-three b in π₂₀(S¹³). Reversal into S³⁶
excludes zero from ⟨b, 3, α(20)⟩. [`ElevenPinch`](src/ElevenPinch.agda) supplies a member m equal
to the sum of two linked bracket values with the degree map at opposite
ends. In the cofiber of degree three on S¹³ these two contributions
cancel by [`MooreCancel`](src/MooreCancel.agda). Exactness gives m = 3v and a shuffle gives
3m = 0. Thus v has order nine by [`NineWitness`](src/NineWitness.agda).

For the upper bound, [`CubicBound`](src/CubicBound.agda) supplies, under truncation, a homomorphism
h from B₅ to C₂₄, up to the third-stem chart, with 4 ker h coming from
π₁₅(J₂(S⁴)). Restricted to B₅[27], h has at most three values and its
kernel has at most three elements by comparison with B₃. This bounds B₅[27]
by nine. The independent witness attains the bound after transport back
from G. Hence B₅[27] is cyclic of order nine. Every element killed by
three in that group is divisible by three. Thus 3x ≠ 0, and x and u
generate the respective primary subgroups by [`ElevenGenerator`](src/ElevenGenerator.agda).

### At seven, a projective obstruction

[`SeventhProjective`](src/SeventhProjective.agda) extends a multiple of the suspension unit on the
projective line through CP⁶. A multiple of the obstruction at the next
cell is independent of the extension by [`SeventhMark`](src/SeventhMark.agda). Vanishing would
contradict the seventh cup power on CP⁷ modulo seven, since the
corresponding power on ΩS³ vanishes by the divided power formula.
The circle filtration bounds B₃[7] by seven and excludes higher powers
as orders. [`SevenPrimary`](src/SevenPrimary.agda) transports the chart along the actual suspension
maps. Write t for the resulting order-seven class in G.

### The integral calculation and the critical sphere

[`FiveLow`](src/FiveLow.agda) proves 672 · 576 · u = 0 for every u in B₃. The calculation
at three then shows that 21u has 2-power order. The same holds for
21 times each class in π₁₅(J₂(S⁴)), since [`RimThree`](src/RimThree.agda) lifts its sixteenth
multiple from B₃. Apply the kernel bound for h to 24x for arbitrary x in
B₅. Since 24 = 8 · 3, it follows that 63x has 2-power order. Surjectivity
of E⁸ and the result at two now give 504G = 0 by [`ElevenExponent`](src/ElevenExponent.agda).

[`ElevenComplete`](src/ElevenComplete.agda) combines the three primary charts by addition. Its
generator is d + (E⁸x(w) + t). The respective projections of 1 in C₅₀₄
are 441, 280 and 288. Thus 378 represents 2d and 252 represents μη².
The chart is explicit given d and w, and its existence is propositionally
truncated. [`SphereThroughEleven`](src/SphereThroughEleven.agda) transports both stem calculations to
one truncation of the sphere spectrum.

[`CriticalTwelve`](src/CriticalTwelve.agda) gives canonical coordinates (H/2, E) on B₁₂ with values
in ℤ × G. Here H is the integral Hopf invariant. The Whitehead square
with sign chosen to give H = 2 supplies the free generator. Inverting
E² from B₁₁ to G and suspending once gives the section with H = 0.
The chosen stable generator therefore lifts to the finite generator of
the chart ℤ × C₅₀₄ ≃ π₂₃(S¹²).

### Splitting the groups on S⁵ and S⁶

The exact exponent is 504 on both spheres. For x in B₅, set y = 63x.
The stable period and the kernel bound give 32y = 0. On elements killed
by 64 the relevant James map has at most two values. Thus 2y comes
from S⁴. Doubling once more removes the π₁₅(S⁷) coordinate in the
quaternionic splitting. This puts 252x in E²B₃. Now 504x lies in that
image and dies stably, so [`ElevenOrderEight`](src/ElevenOrderEight.agda) makes it zero. Every
double in B₆ comes from B₅, and the same argument applies after one
more suspension. Surjectivity onto G proves minimality in both cases.
See [`ElevenLowExponent`](src/ElevenLowExponent.agda).

Let q be the quaternionic projection. The kernel of E on B₅ has just
two elements, generated by E(q η₇ σ₈) by [`FifthImage`](src/FifthImage.agda). The order-two
class E(q ε₇) has nonzero suspension. Indeed, if it were in that kernel,
the top quaternionic coordinate would make ε equal either to zero or to
ση after stabilization. Its next suspension vanishes, so [`SixthCriterion`](src/SixthCriterion.agda)
identifies E²(q ε₇) with w₆ν₁₁². This proves w₆ν₁₁² ≠ 0 in [`SixthNonzero`](src/SixthNonzero.agda).
The two classes on S⁵ give the two independent axes of ker E⁸ in
[`ElevenFive`](src/ElevenFive.agda).

Choose v on S⁶ with E³v = η₉σ₁₀ and put b = vν₁₄. Then E³b = w₉ν₁₇
by [`NineNu`](src/NineNu.agda). If 2b were zero, the residue calculation of [`SixthSquare`](src/SixthSquare.agda)
applied to the stable direction ση would force w₆ν₁₁² to vanish.
But 2b maps to zero on S⁷, so [`SixNuLift`](src/SixNuLift.agda) gives **2b = w₆ν₁₁²**.
The order-four class b attains the upper bound on the stable kernel
in [`SixthSplitting`](src/SixthSplitting.agda).

Finally, any lift of a chosen stable generator has order 504 by the
exponent calculation. That lift splits the quotient on each sphere,
giving B₅ ≃ C₂² × C₅₀₄ and B₆ ≃ C₄ × C₅₀₄.

## Reusable arguments

* [`TodaReversal`](src/TodaReversal.agda) reverses triples by mapping into a pointed target. [`TodaLifting`](src/TodaLifting.agda) transfers members when the two nullhomotopies lift. [`SphereDual`](src/SphereDual.agda) supplies the needed connectivity estimates for spheres.
* [`MultipleLift`](src/MultipleLift.agda) composes lifting properties of homomorphisms F. Given m·y = F(x), one seeks t with F(t) = y and m·t = x. [`PrimeTransfer`](src/PrimeTransfer.agda) uses this to compare torsion subgroups.
* [`JointImage`](src/FourJoint.agda#L5) counts simultaneous values of homomorphisms. [`CyclicStabilization`](src/CyclicStabilization.agda) combines cyclic kernel bounds with lifts of stable charts.
* [`EvenHopfSplitting`](src/EvenHopfSplitting.agda) abstracts the splitting by half an even invariant and a suspension coordinate used in [`CriticalTwelve`](src/CriticalTwelve.agda).

## The extension on the three-sphere

Write B = π₁₄(S³), and let f = E¹⁰ land in π₂₄(S¹³). Choose a stable 2-primary generator d as in the eleventh-stem calculation. The restriction of f to B[8] gives a split exact sequence

~~~text
0 → C₂ × C₂ → B[8] → ⟨2d⟩ → 0.
~~~

1. **Kernel.** [PrimaryAtEight](src/PrimaryAtEight.agda) extends the calculation of the kernel on involutions to all elements of 2-power order. The kernel consists of values of the [Whitehead construction](src/PrimaryImage.agda) on π₁₄(S⁶). [ThirdAxes](src/ThirdAxes.agda) uses ε₆ and a class v with E³v = η₉σ₁₀. Their images span the kernel. The James invariant with values in π₁₄(S⁵) separates the four sums.
2. **Image.** On π₁₆(S⁵) a different [James invariant](src/FourthJamesLive.agda) vanishes on suspensions from S⁴ and takes equal values on classes with equal stabilization. It detects some 63-fold multiple. Such multiples stabilize into the subgroup killed by eight. If d lifted from B, all these stable values would be represented by suspensions from S⁴, a [contradiction](src/ThirdObstruction.agda). Every odd residue modulo eight is a unit. [StableParity](src/StableParity.agda) therefore gives a half modulo four for each image residue.
3. **Section.** [ElevenLowLift](src/ElevenLowLift.agda) lifts 126 times any stable class to B[8]. Taking 3d gives 378d = 2d. If l is this lift, then 4l is in the kernel. Its James invariant in π₁₄(S⁵) vanishes since this target has exponent two. Detection on the kernel gives 4l = 0, and 2d has order four. [ThirdSection](src/ThirdSection.agda) constructs the section.
4. **Assembly.** [ProductLift](src/ProductLift.agda) gives the product chart by adding the section and the kernel map. [ElevenIntegral](src/ElevenIntegral.agda) proves that 168 annihilates B and combines the chart with the factors of orders three and seven. [ElevenUnstable](src/ElevenUnstable.agda) eliminates the choices into the truncated classification. The [low-sphere table](UNSTABLE.md#the-low-spheres) lists the consequences of the two Hopf fibrations.
