# Uniform synthetic Hopf fibrations from finite carriers

Expositional working manuscript, 20 November 2026. Statements below describe the
frozen checked construction. Renamed modules are its library migration; consult
the release status for their own validation. The purpose is to explain the proof
and its relationship to prior work, not to claim a priority result or a formal
comparison with every classical model of a Hopf fibration.

## 1. The result and its precise scope

For each d in {0, 1, 3, 7}, the construction supplies a multiplication
μ : Sᵈ × Sᵈ → Sᵈ, a point e, paths μ(e,x) = x and μ(x,e) = x, and a path
between the two specified unit paths at e. Every left and right translation is
an equivalence. It then supplies a type family F over Sᵈ⁺¹ and an equivalence

    E : (Σ z : Sᵈ⁺¹, F z) ≃ S²ᵈ⁺¹.

The displayed projection is π = pr₁ ∘ E⁻¹. It has actual identifications of
the two pole fibres with Sᵈ and, for arbitrary z, a term of
∥ hfiber π z ≃ Sᵈ ∥. The proof does not replace this last truncation with a
simultaneous trivialization of all fibres. The meridian transport equation
identifies the clutching action with the chosen multiplication.

There are four rows, including the double-cover-shaped real row S¹ → S¹.
The signed finite multiplication is shared by the rows; the disconnected case
requires its own finite division argument. No H-space structure on S⁷ is supplied
as an assumption. Both assistants use their standard sphere types at the final
interface, rather than a newly declared type named “sphere”.

The general passage from an H-space with invertible translations to a family
over its suspension belongs to the established synthetic Hopf construction.
The HoTT Book treats the circle and the general H-space construction in §8.5.
The finite carrier construction of the required operation is the additional
development explained here. [HoTT Book](https://homotopytypetheory.org/book/)

## 2. Arithmetic data and the common finite geometry

The four tags select the scalar, complex, quaternionic and octonionic coordinate
blocks inside one eight-coordinate bilinear formula. Coordinates outside the
chosen block are fixed. The implementation proves the required unit equations,
closure of the coordinate blocks, and the norm and sign certificates used by
the geometric construction. It reasons about finite coordinate data rather than
importing an analytic unit sphere, real normalization or a topological
realization theorem.

For a product-grid cell p, the signs of its possible output coordinates select
a target rectangle T(p). An unresolved sign leaves a coordinate free; a proved
positive or negative sign places it on the appropriate extreme face. Inactive
coordinates remain at the midpoint. The output is placed on the chosen unit
axis of the common product grid. In the Rocq implementation the coordinate
endpoints are 0 and 128 and the midpoint is 64. These are certified finite-mesh
parameters, not extra assumptions about a continuum.

Three properties are needed: T(p) lies in the target boundary, taking a face
of p refines its allowed target, and the appropriate constant-section map on
T(p) is an equivalence. The finite norm/sign argument supplies the first two;
the box-section construction supplies the third. The code preserves these as
separate reusable interfaces.

The normed-algebra background and the relationship of the four division
algebras to sphere constructions are classical; Baez gives an extensive account.
The particular certified rectangles and their coherent-section implementation
are statements proved by this project, not results imported from that survey.
[Baez, *The Octonions*](https://arxiv.org/abs/math/0105155)

Uniformity here has a specific meaning. One algebra tag chooses the active
coordinates, their boundary chart and the resulting standard sphere. The same
finite multiplication, carrier construction, section extension and normalization
interfaces then produce each row. The final theorem is indexed by that tag;
it is not assembled by selecting three unrelated pre-existing sphere products.
The division argument has low-dimensional branches: the real case needs a finite
table, the circle has its own coefficient probe, and the higher cases use a
connectivity estimate. These branches supply the same division interface to the
shared final assembly. This is uniformity across the four selected algebras,
not a theorem producing a division algebra in every dimension.

Source families: Rocq `Algebra.FiniteAlgebra`, `Carriers.ArithmeticCarrier`,
`Carriers.ArithmeticCollage`; Agda `Hopf.Algebra`, `Hopf.Geometry`,
`Hopf.Carriers.FiniteGridCarrier` (see the complete module map for
exact placement). The geometry retains finite-dimensional parameters even where
the current Hopf instances only use the four selected algebras.

## 3. Coherent sections on a graded family of cells

The word “cochain” in the source means a coherent cellwise section with values
in a type X. It does **not** mean an element of an abelian cochain complex.
Let p have a natural-number rank, let ∂p denote its proper faces, and let U be
a predicate on cells. A membership certificate for p supplies membership in U
for every inclusive face of p. This choice makes restriction of certificates
compute by ordinary function application.

At height zero the section type is the unit type. Schematically the successor
stage has the following form, with the actual membership certificates included:

    Cⁿ⁺¹(U; X) = Σ s : Cⁿ(U; X),
        Π (p of rank n) (u : certificate U p),
          Σ x : X, restriction(s, ∂p, u) = constant(x).

A cell is therefore attached with its whole matching path. Subsequent stages
retain these paths and their dependencies. Restriction, coefficient maps,
constant sections and comparisons are defined alongside the stages. Rank bounds
prove that sufficiently high stages stabilize. They also justify restricting
the unit-axis comparison to a smaller height.

The formal development writes out a bounded sequence of successor instances to
control elaboration. The induction pattern is structural: it does not list the
points of an enormous grid. The numbers in stage names consequently have
mathematical meaning and remain in the library organization.

The use of matching data for inverse diagrams has a useful conceptual relation
to Reedy-style descriptions of dependent contexts. Shulman's work supplies that
broader setting. Here the required finite towers and their restriction laws are
constructed explicitly in the internal type theory; no external Reedy-model
theorem is used as a proof oracle.
[Shulman, *Univalence for inverse diagrams and homotopy canonicity*](https://arxiv.org/abs/1203.3253)

This distinction also limits the comparison with general diagram formalisms:
the checked construction uses bounded matching towers, not a claimed internal
definition of arbitrary semi-simplicial types. Its rank bounds, certificates
and restriction equations are explicit hypotheses of the reusable lemmas.

Source families: Rocq `Cochains.GradedSections`, restriction/excision/postcomposition
modules; Agda bounded cochains, matching objects, section restriction and stage
stability modules. A future upstream contribution should present the general
section machinery separately from the numerical Hopf applications.

## 4. Solidity and construction of the operation

“Solid” is shorthand for a precise statement about a constant-section map:

    constant : X → Cⁿ(T(p); X)

is an equivalence at the coefficient universes and heights used. It is not an
assertion that X is contractible. Given a boundary b, the type
Σ x : X, b = constant(x) is contractible because it is an equivalence fibre
with the path orientation reversed. Products of these extension fibres remain
contractible. Hence forgetting an extension layer is an equivalence.

The Rocq construction organizes this argument with a carrier correspondence
(called a collage in the code). One projection forgets source extensions and
retains the target section. A second comparison identifies the source-side
description with an ordinary source cochain: the extra index is a contractible
type of inclusion witnesses. Inverting these proved equivalences, then applying
the source sphere chart, yields the raw multiplication.

The Cubical construction instead packages coherent extension data, its
restriction laws and the resulting normalized evaluation map. The selected
extension data are supplied by a proved contractible space of choices. Its
evaluation of the actual target section yields the same kind of raw operation.
There is no assertion here that the two assistants' chosen operations have
already been formally identified with each other.

This is an application of ordinary equivalence-fibre and dependent-sum
reasoning. The complete boundary data, rather than only the values at vertices,
are essential to every successive extension. Source anchors are
`Carriers.CollageInversion3` and its higher stages in Rocq, and the extension-data
and evaluation modules under `Hopf.Carriers` in Agda.

## 5. Unit-axis comparisons without discarding coherence

Finite arithmetic puts either unit-axis carrier inside a common wall carrier.
The corresponding principal carrier computes as the coordinate identity on
one axis and the checked block interchange on the other. What must be compared
is the **full restricted section**, including its matching histories.

Rocq's compatible comparison recursively records an equality of cell values
and an equality obtained after transporting both boundary terms. Its own
constant-comparison map is an equivalence on the local solid regions. The
joint inversion and evaluation lemmas therefore give the full required section
equality.

Agda records a normalized map as a function together with its specified action
on constant sections. The rank-bounded comparison passes through equivalences
of these normalized-map spaces. Rank-eight evaluation supplies the actual
octonionic premise to the final factory. There is no replacement of equality
of normalized maps by equality of their first projections.

These proofs are the implementation-specific coherence work in this
construction. They are not immediate consequences of the sign table, nor are
they hidden uses of associativity of octonions. The source organizes them as
reusable carrier refinement and coefficient-change lemmas.

## 6. Division, including the disconnected real case

The unit-axis section equations first show that the raw translations at the
distinguished unit are equivalences. In the positive-dimensional cases,
sphere-detecting coefficient spaces convert section observations into these
equivalences. The predicate that a map is an equivalence is a proposition, so
connectedness then extends the result to all translations. For dimensions at
least two the probe is a loop space and the detection argument uses Freudenthal;
it assumes no H-space structure on S³ or S⁷. The circle uses its established
library loop-space description (and, in Rocq, the established circle H-space)
as a coefficient tool. Its newly constructed multiplication still comes from
the same finite factory, not from substituting that library operation.
The general synthetic suspension theorem is treated in the HoTT Book §8.6.
[HoTT Book, Chapter 8](https://homotopytypetheory.org/wp-content/uploads/2013/03/hott-online-611-ga1a258c.pdf)

For S⁰, connectedness is unavailable. The implementation evaluates the same
finite factory at the four pairs of poles and identifies the resulting table
with sign multiplication. Each translation is a permutation of the two poles.
This gives both division laws directly. In particular, changing the preferred
pole is done by an equivalence, not by postulating a path between the poles.

The present method is distinct from Buchholtz–Rijke's modified Cayley–Dickson
construction of the quaternionic H-space. Their construction is an important
synthetic predecessor and comparison point. An associativity result for our
chosen operation would require its own proof or a suitable comparison theorem;
it does not follow just from sharing the Cayley–Dickson background.
[Buchholtz–Rijke, *The Cayley–Dickson Construction in Homotopy Type Theory*](https://articles.math.cas.cz/10.21136/HS.2018.02)

## 7. Normalization and coherent units

For a pointed type with raw operation m and point e, put L(y)=m(e,y) and
R(x)=m(x,e). When both maps are equivalences, define

    μ(x,y) = L⁻¹(m(R⁻¹(L(x)), y)).

The inverse laws give left and right unit homotopies. The development also
supplies their agreement at e: Rocq uses the adjoint triangle in its specified
normalization, while Agda has a reusable path-level adjustment of a unit
homotopy. The adjustment preserves the multiplication. The division laws for
all translations survive normalization by composition of equivalences.

The resulting H-space record retains μ, the two homotopies and their coherence.
No associativity claim is needed to carry out the next step. The formulas and
coherence proofs are visible in `Homotopy.SphericalNormalization` and
`Homotopy.SphericalCoherence` in Rocq and `Hopf.Homotopy.HSpaceNormalization`
in Agda. These are reusable constructions on pointed types, not octonion-only
formulas.

The generic normalization formula should be distinguished from the final
pointed-sphere convention. Rocq normalizes at the south pole, then transports
the resulting structure along `north_to_south_equiv` to the standard `psphere`
point. This is a pointed equivalence induced by suspension pole exchange.
It works for the real case as well: no path between the two points of S⁰ is
asserted. The public operation includes this transport, so a comparison of
displayed formulas must also track the chosen sphere chart and point.

## 8. The family, total sphere and projection

Use univalence to glue the two pole fibres of the suspension along a
translation equivalence. The resulting total space is equivalent to the join
Sᵈ * Sᵈ. The library's join/suspension sphere equivalences identify that join
with S²ᵈ⁺¹. Defining π through this equivalence also gives the compatibility
between π and the family projection, and hence the claimed homotopy-fibre
charts. This is the standard synthetic Hopf-assembly portion of the proof.
[Coq-HoTT's Hopf construction](https://hott.github.io/Coq-HoTT/alectryon-html/HoTT.Homotopy.Hopf.html)

The displayed conventions differ: Rocq's meridian indexed by x transports y
to μ(x,y), while the Cubical version displays μ(y,x). Each equation is proved
for its own family and charts. Any later comparison between the two
formalizations must account for this convention; it should not silently identify
the operations or the clutching equations.

## 9. Foundations and implementation boundaries

The Rocq build uses ordinary identity types and the standard Coq-HoTT
univalence/extensionality and HIT infrastructure. It rejects SProp in every
project/dependency compile and performs recursive kernel validation. The eight
endpoint assumptions and their role are listed in `FOUNDATIONS.md`. This is a
relative HoTT formalization, not an axiom-free development in bare Rocq.

Cubical Agda derives the relevant paths and equivalences using its safe cubical
facilities. The ordinary inductive identity type used to organize some
computations is proved equivalent to the cubical path type. No extra strict
dimension type or equality-reflection rule is introduced. The underlying
Cubical theory still has its usual interval, partial-element, composition and
Glue infrastructure. The foundational literature supplies semantics for
univalence and suitable higher inductive constructions; this project does not
prove a general conservativity or compiler-correctness theorem.
[Cohen–Coquand–Huber–Mörtberg](https://arxiv.org/abs/1611.02108),
[Coquand–Huber–Mörtberg](https://arxiv.org/abs/1802.01170)

The concrete implementation follows Cubical Agda's computation model, including
its documented restrictions on indexed matching. Computational transparency and
record eta must therefore be changed with proof checks, not treated as cosmetic
formatting decisions.
[Cubical Agda documentation](https://agda.readthedocs.io/en/v2.9.0/language/cubical.html)

The implementation background is described by Vezzosi, Mörtberg and Abel:
the compiler adds computational univalence and higher inductive types to Agda.
That paper explains the language infrastructure; it is not evidence for this
project's finite-carrier comparison lemmas, which are separately checked here.
[Vezzosi–Mörtberg–Abel, *Cubical Agda*](https://doi.org/10.1017/S0956796821000034)

## 10. Performance, reusable code and remaining exposition

The frozen four-case source-only laptop runs took 2,565.069 seconds in Rocq
(including recursive checking) and 4,844.974 seconds in Agda. A subsequent
source-only Rocq build with all retained manuscript supplements took
3,170.305 seconds, or 3,170.953 seconds including its additional audit overhead.
These scopes differ. They are not directly comparable language benchmarks.
Toolchain installation is excluded, while project and selected library sources
are freshly checked. The new migration has its own receipts and must not inherit
these timings merely because it was generated from checked sources.

Useful general contributions include graded coherent sections, restriction and
coefficient laws, local extension-fibre lemmas, compatible carrier comparisons,
normalized-map comparisons, unit normalization, and translation-based Hopf
assembly. The library migration preserves this machinery. It removes incidental
checkpoint names, separates subjects and clients, and avoids printing hundreds
of internal assumption reports when the external reports and recursive audit
already provide the required acceptance evidence.

The optional Rocq supplements have separate, bounded claims: specified chart
change laws; an 8-truncated quaternionic associativity result with an explicit
untruncated obstruction; certain octonionic identities; and additive integral
cohomology of the attachment. Unrestricted quaternionic associativity for this
chosen product, the full Moufang law, the integral cup-square/Hopf-invariant
calculation, and identification of the attachment with the classical octonionic
projective plane are not established by the core result. See the frozen
supplement report rather than inferring these assertions from its filenames.

A publication version still needs a detailed lemma-by-lemma exposition of the
finite norm/sign estimates and the two carrier-comparison implementations,
review of attribution for adapted helper lemmas, and a literature/novelty review
by the authors. This document deliberately distinguishes these editorial tasks
from the already checked H-space and fibration endpoints.

[The performance table](PERFORMANCE.md) records the separate measurements for
the new library layouts. Its receipt links and source binding distinguish a
checked theorem from a build-time claim. In particular, the Dune development
build does not include the additional recursive Rocq audit and should not be
compared with that audit-inclusive total as if the scopes were identical.

## Proof details

The following appendices give the principal project-specific proof steps before
the bibliography. More exhaustive declaration-level reading guides are in
`../rocq/PRODUCERS.md` and `../agda/AGDA-PRODUCERS.md`; their links follow the new
module paths.

### Appendix A. Why a single output sign persists on a cell

Here is the concrete Rocq estimate behind the target carrier. Write
E(x)=Σᵢ |xᵢ|² for the integer-valued squared norm on eight coordinates. The
polynomial identity E(xy)=E(x)E(y) is proved by reifying the two polynomials into
Coq-HoTT's verified ring procedure. The tactic constructs a proof checked by the
kernel; it does not accept a numerical test as evidence for an identity. The
quaternion-pair multiplication convention is explicitly the Buchholtz–Rijke
convention used in the source.

Suppose x and y lie in the cube with coordinate magnitudes at most N, and each
lies on its boundary. Then E(x) and E(y) are at least N². If every coordinate of
xy had magnitude at most 16N, its energy would be at most 8(16N)². For the chosen
N=64 this is strictly less than N⁴, contradicting the norm identity. Consequently
some output coordinate has magnitude strictly greater than 16·64=1024.

Two integer vertices of the same mesh cell differ by at most one in each
coordinate. For one scalar product, the decomposition

    ab − a′b′ = (a−a′)b + a′(b−b′)

gives an error bound 2N. Each output coordinate is a signed sum of eight such
products, so its error is at most 16N. The coordinate just selected therefore
cannot change sign anywhere among the vertices of the product cell. This
argument is uniform over symbolic coordinates and cells: it does not enumerate
all grid points or all products of cell pairs.

`product_variation`, `margin_keeps_sign` and `product_signed_chart64` in
[Geometry.Cells](../../ordinary/rocq/project/Geometry/Cells.v) implement this chain.
[Geometry.GridCharts](../../ordinary/rocq/project/Geometry/GridCharts.v) converts it to
`cell_chart`; [Algebra.FiniteAlgebra](../../ordinary/rocq/project/Algebra/FiniteAlgebra.v)
proves that the selected coordinate is active in the chosen algebra block.
Inactive coordinates of the product are zero by `supported_product`.

The carrier rectangle uses all available sign information, rather than only
the one selected coordinate. `arithmetic_bounds` pins an active positive output
to the upper face, an active negative output to the lower face, leaves an
undetermined output free, and fixes inactive coordinates at the midpoint.
Opposite strict signs cannot coexist. A source face has fewer allowable vertices,
so a sign established on a cell remains valid on its faces. This proves carrier
monotonicity. The existence of at least one active signed coordinate places the
rectangle in the target boundary. Its product-box presentation supplies the
constant-section equivalence. These are respectively `output_monotone`,
`output_image` and `output_solid` in
[Carriers.ArithmeticCarrier](../../ordinary/rocq/project/Carriers/ArithmeticCarrier.v).

The estimate is an internal finite arithmetic certificate. The proof does not
normalize vectors by a real square root, assert an analytic approximation
theorem, or rely on identifying an externally realized grid with a sphere.
The source and target charts are independently proved equivalences of coherent
section spaces. Agda's corresponding certificate and box interfaces play the
same roles, although a cross-assistant equality of implementations is not claimed.

### Appendix B. What the compatible comparison actually retains

Let a successor cochain have previous stage s and, at a cell p, value x together
with matching path a : restriction(s)=constant(x). For two cochains, an equality
of values x=y alone is insufficient. The recursive comparison contains a lower
comparison v, a relation witness w between the current values, and the equation

    transport₂(relation, a, b, restrict(v)) = constantRelation(w).

For the equality relation, this is the compatibility of the comparison with
both full matching paths. It is built recursively in `rel1`, `rel2`, … of
[Cochains.GradedSections](../../ordinary/rocq/project/Cochains/GradedSections.v). Restriction
and constant comparisons are defined alongside it, so the next layer receives
the actual boundary history, not a newly chosen unrelated filler.

The local constant-comparison map is an equivalence on the specified solid
regions. A compatible joint extension can therefore be recovered from its
lower data. In [Carriers.JointEvaluation8](../../ordinary/rocq/project/Carriers/JointEvaluation8.v),
`joint_carried8` performs three explicit steps: invert the joint-base map;
transport the resulting comparison along the two equations tying the fillings
to the source sections; invert the repeated-comparison map. Finally the equality
relation is decoded into equality of whole source cochains. This explains why
the proof survives the higher-dimensional unit-axis boundary obligations that
were not addressed by vertex tables alone.

In Agda the corresponding endpoint comparison is a path in `NormalizedMap`, a
dependent pair of a map and its specified action on constant sections. Its eighth
layer reconstructs both the resulting cochain at arbitrary input and the cochain
at each interval point of the constant-input path. The final paired comparison
also retains the chosen extension data and their unit path. The detailed module
sequence is in the octonionic section of
[the Agda producer guide](../agda/AGDA-PRODUCERS.md). This is the place where the
implementation supplies the higher compatibility, rather than appealing to a
general statement that arbitrary choices of carrier fillers agree.

### Appendix C. Detecting an equivalence from a coefficient test

For an endomap u : A→A, if precomposition (−∘u) on A→A is an equivalence, choose
v as the preimage of the identity. This gives v∘u=id. Applying injectivity of
precomposition to u∘v and id gives u∘v=id as well. Thus both inverse laws, not
only a split-injection law, are available.

The higher-sphere argument uses a probe q : Sⁿ→ΩΣSⁿ. Freudenthal supplies enough
connectivity for postcomposition by q on the relevant function space to be
connected. Given an equivalence on maps into the probe, the candidate inverse
and its two equations can be lifted merely. Since `isEquiv u` is a proposition,
those truncated choices can be eliminated to prove that u is an equivalence.
The code verifies the connectivity inequalities with the libraries' respective
index conventions. See `detects_by_connected_post` and `high_sphere_probe_detects`
in [Rocq SphereProbes](../../ordinary/rocq/project/Homotopy/SphereProbes.v), and
`Higher.unitConnected` and `Higher.detects` in
[Agda SphereProbes](../../../shared/src/Hopf/Homotopy/SphereProbes.agda).

The low-dimensional probes use the two-point type and circle directly; their
based loop descriptions are standard library results. The real Hopf instance
still proves its division laws by the finite table because its domain is not
connected. The generic detector, the finite real calculation and the positive
connectedness extension are distinct lemmas used by one final assembly.

### Appendix D. Normalization and the unit square

The normalization step can be understood independently of the grid. Suppose
`m : A → A → A`, choose e : A, and write L(x)=m(e,x), R(x)=m(x,e). Assume L
and R are equivalences. Their inverse laws construct the two unit paths for

    μ(x,y) = L⁻¹(m(R⁻¹(L(x)), y)).

For the left unit, L(e)=R(e) by the definitions. The inverse law for R
therefore identifies R⁻¹(L(e)) with e. Substitution reduces the remaining
expression to L⁻¹(L(y)), and the inverse law for L finishes the path to y.
For the right unit the middle expression is R(R⁻¹(L(x))); the other inverse
law for R and then the inverse law for L give x. These are paths obtained from
specified equivalence data, rather than judgmental equalities.

If every raw translation is an equivalence, every normalized translation is
too. With x fixed it is a raw left translation followed by L⁻¹. With y fixed
it is the composite

    L⁻¹ ∘ m(−,y) ∘ R⁻¹ ∘ L.

The remaining unit-square issue is real: independently chosen left and right
unit homotopies need not agree at e by definition. The Cubical implementation
uses the following general adjustment, which leaves μ unchanged. Let
l(x) : μ(e,x)=x and r(x) : μ(x,e)=x, and define

    r′(x) = ap(μ(x,−), r(e))⁻¹ · ap(μ(x,−), l(e)) · r(x).

All three factors have the required matching endpoints. Set f=μ(e,−).
Naturality of l at the path r(e) gives

    ap(f,r(e)) · l(e) = l(f(e)) · r(e).

Naturality at l(e), followed by right cancellation, also gives
ap(f,l(e))=l(f(e)). Substituting this equation in the previous display and
cancelling on the left yields l(e)=r′(e). Thus the specified left homotopy
and the adjusted right homotopy form a coherent H-space. This uses path
composition, naturality and cancellation; it makes no associativity claim
about μ. The code supplies the requisite higher paths rather than treating
these calculations as strict equalities.

The declarations `homotopyNatural`, `homotopySelf` and `Coherence.corner` in
[HSpaceNormalization](../../../shared/src/Hopf/Homotopy/HSpaceNormalization.agda)
implement that calculation. Rocq instead uses the adjoint triangle for its
chosen R-inverse in
[SphericalCoherence](../../ordinary/rocq/project/Homotopy/SphericalCoherence.v), then
transports the same normalized structure to the preferred sphere point.
The two implementations need not choose identical unit paths to establish
the stated endpoint contracts.

### Appendix E. Why invertible translations give the total join

The Cubical assembly makes the role of both divisions particularly explicit.
For a type A with multiplication μ, right translation by b is used to define
a family over Susp A: the two pole fibres are A, and its meridian at b is
univalence applied to a↦μ(a,b). There is an intermediate pushout P of the span

    A ←[first projection] A×A [μ]→ A.

Its left and right copies map to the corresponding pole fibres of the total
family. The glue at (a,b) maps to the dependent path over the meridian at b
whose endpoints are a and μ(a,b). Univalence's computation rule provides
that dependent path. The implementation constructs the inverse and both
inverse homotopies, giving P≃Σz F(z).

Now use left translations. The map (a,b)↦(a,μ(a,b)) on A×A is an equivalence:
at a fixed a, its second coordinate is an equivalence. It identifies the
displayed span with the span of the two projections A×A→A. The latter pushout
is A*A. Concretely, the inverse comparison sends a join edge from a to c to
the pushout edge indexed by (a,μ(a,−)⁻¹(c)), followed by the appropriate
inverse-law path at the right endpoint. The checked homotopies retain that
endpoint correction and the equivalence triangle needed on the glue.

This explains why the general family-to-join argument needs both translation
directions, while needing neither connectedness nor associativity of μ.
Connectedness is used earlier to obtain division in the positive-dimensional
instances. The disconnected real instance enters this same assembly after
its finite division proof. The source is
[TranslationHopf](../../../shared/src/Hopf/Homotopy/TranslationHopf.agda), factored
with attribution from the pinned Cubical Hopf development; the broader
synthetic construction is the one discussed in §8 above.

Finally, suppose E : (Σz:B F(z))≃T is the chosen equivalence with a standard
total sphere, and put π=pr₁∘E⁻¹. A point (t,p) of the homotopy fibre of π at b
gives a point of F(b) by transporting the second coordinate of E⁻¹(t) along
p. Conversely, x:F(b) gives t=E(b,x), with the fibre path obtained by applying
pr₁ to the inverse law E⁻¹(E(b,x))=(b,x). The equivalence laws give both
round trips. This is the generic fibre-of-a-dependent-sum projection argument,
applied after the total-space equivalence.

`projectionTotal` and `fiberChart` in
[SphericalTranslationHopf](../../../shared/src/Hopf/Homotopy/SphericalTranslationHopf.agda)
record the resulting equations. The final statement about arbitrary spherical
fibres is obtained by proposition-valued elimination on the suspension. It
does not choose a global family trivialization. The small sign-multiplication
control also present in that module is separate from the public finite-factory
real instance: the latter is supplied by
[HopfSpheres](../agda/src/Hopf/Spheres/HopfSpheres.agda) through the same shared
assembly as the other three rows.

## Bibliography

1. The Univalent Foundations Program. *Homotopy Type Theory: Univalent
   Foundations of Mathematics*. Institute for Advanced Study, 2013.
   <https://homotopytypetheory.org/book/>.
2. John C. Baez. *The Octonions*. Bulletin of the American Mathematical Society
   39 (2002), 145–205. <https://arxiv.org/abs/math/0105155>.
3. Ulrik Buchholtz and Egbert Rijke. *The Cayley–Dickson Construction in Homotopy
   Type Theory*. Higher Structures 2(1) (2018), 30–41.
   <https://articles.math.cas.cz/10.21136/HS.2018.02>.
4. Michael Shulman. *Univalence for inverse diagrams and homotopy canonicity*.
   Mathematical Structures in Computer Science 25 (2015), 1203–1277.
   <https://arxiv.org/abs/1203.3253>.
5. Cyril Cohen, Thierry Coquand, Simon Huber and Anders Mörtberg. *Cubical Type
   Theory: A Constructive Interpretation of the Univalence Axiom*. TYPES 2015,
   LIPIcs 69 (2018), 5:1–5:34. <https://doi.org/10.4230/LIPIcs.TYPES.2015.5>.
6. Thierry Coquand, Simon Huber and Anders Mörtberg. *On Higher Inductive Types
   in Cubical Type Theory*. <https://arxiv.org/abs/1802.01170>.
7. Coq-HoTT contributors. Pinned library at
   a030184c0bfc9d61f3bcd33c67660b800e106427 (V9.1).
   <https://github.com/HoTT/Coq-HoTT>.
8. Cubical contributors. Pinned Cubical library at
   c37782bb4e382dc41035e0970409a0c17b55e6ce (0.9).
   <https://github.com/agda/cubical>.
9. Andrea Vezzosi, Anders Mörtberg and Andreas Abel. *Cubical Agda: A dependently
   typed programming language with univalence and higher inductive types*.
   Journal of Functional Programming 31 (2021), e8.
   <https://doi.org/10.1017/S0956796821000034>.

Primary bibliographic pages and upstream guidance were consulted on
20 November 2026. Project statements above are traced to project source, not
attributed wholesale to these references. Machine-readable references are in
`references.bib`.
