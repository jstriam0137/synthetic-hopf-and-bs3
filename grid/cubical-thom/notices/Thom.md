# The integral Thom cup square on the finite Hopf projections

In safe one-level Cubical Agda, `HopfResearch.ThomSquare.Oriented.module-law` proves
`v ⌣ U ≡ Φ(j* v)` for the pinned Cubical integral Thom isomorphism, followed by
`thom-square` and `thom-unit`. The input is the library's oriented family of suspended
fibres. The proof on every meridian uses path induction and the pointedness of cup
multiplication in its right argument.

`HopfResearch.SphericalThom.SphereFamily` proves Euler primitivity when a sphere
family over a sphere has a spherical total space of a different positive dimension.
Gysin exactness gives surjectivity at the Euler cup map. A surjective map
between these infinite cyclic groups is an equivalence. The Thom isomorphism
therefore takes the Euler generator to a top generator. The cofiber comparison
uses the sphere equivalence of total spaces and its projection triangle.
The two positive groups each receive an explicit equivalence from the integers.
The square of the lower generator is the upper one. With these orientations
the integral cup-square coefficient is one.

`HopfResearch.FiniteThom.quaternionic-classes` and `octonionic-classes` inhabit
these types on the literal pushouts along the published projections.
`CheckThom.agda` imports both declarations and checks their coefficients.
The results concern integral cohomology of the mapping cones. Comparing
the source maps with the classical coordinate projections and computing their
stable orders remain separate goals.

The portable source ZIP contains the 780 nonbuiltin modules in the external
client's graph, the graph, hashes, licenses and attribution. Compiler primitive
sources and the executable are checked against pinned SHA-256s. The library
depends on the primitive Cubical interval, paths, composition and transport,
and uses its higher inductive types. The checker enforces safe mode with
guardedness enabled. Some finite-core sources have the pinned compiler's
indexed-match warnings about reduction after transport.

Extract the ZIP into a new directory in WSL or Linux. With the pinned Agda 2.9.0
runtime installed, run

```sh
python3 build.py --runtime /home/user/octo-c151-20261120/agda/runtime --output ./evidence-clean
```

The output directory must be new. A fresh native source directory is allocated
under the system temporary directory by default. The build checks all
nonbuiltin sources, the independent client and the exact compiler dependency
graph. File hashes, commands, timing and sampled aggregate process RSS and swap
are recorded in the output directory. Compiler installation is outside the
measurement. Local development receipts from `check.py` use a previously
verified dependency workspace and are incremental.
