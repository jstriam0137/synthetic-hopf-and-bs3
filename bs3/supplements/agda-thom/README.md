# Thom classes and the suspension kernel for the BS³ Hopf projections

The four safe one-level Cubical Agda modules specialize the spherical Thom calculation and Brunerie’s critical suspension kernel to the actual quaternionic and octonionic projections on the BS³ branch.

| Module | Public result |
| --- | --- |
| [SphereMapThom](SphereMapThom.agda) | Constructs Thom generators and their cup-square equation from a sphere map with an actual spherical fibre chart at one point and the dimension inequality appearing in `ForMap`. Its proof identifies the induced projection with the input map. |
| [BS3Thom](BS3Thom.agda) | Supplies the required input for the published BS³ projections S⁷ → S⁴ and S¹⁵ → S⁸. The quaternionic chart uses the pointing of the projection to select an element of the principal fibre. The octonionic chart uses the published base-fibre equivalence. |
| [BS3SuspensionKernel](BS3SuspensionKernel.agda) | Takes the homotopy classes of the two pointed projections. For each class, suspension vanishes precisely when the class is an integer multiple of the Whitehead square, with the existential truncation of Brunerie’s theorem. |
| [BS3PlaneClasses](BS3PlaneClasses.agda) | Supplies generators in degrees 4 and 8 for the native quaternionic projective plane and in degrees 8 and 16 for the native Cayley attachment. In each case the lower generator squared is the upper generator in the specified Thom bases. `AlongEquivalence` transports the square across a change of universe. |

The square is oriented in the Thom bases. Comparison with an independent classical orientation, and the stable orders 24 and 240 of the chosen classes, require further theorems.

## Build

Use Python 3.11+ and the pinned Agda 2.9.0 runtime on Linux or WSL. The runtime directory contains the executable `agda` and its `data/agda/2.9.0/lib/prim` tree. Set `AGDA_RUNTIME` to that directory. The output path must be new.

```sh
python3 check.py "$NEW_OUTPUT"
```

The source package carries both unmodified source archives under `inputs/`. In the project workspace the driver also recognizes their existing release locations. Independent copies can be supplied with `--bs3-archive` and `--research-archive`.

The clean driver begins with zero project and dependency interfaces, runs one compiler at a time, records commands and resources, and checks the four terminal dependency graphs against the original source hashes. The source-level foundations audit records compiler primitives, pinned library interfaces and elaboration options. The cohomology and Brunerie arguments come from the research archive. The quaternionic universe comparison and binding to the actual projections come from the four supplemental modules. No grid multiplication or grid reader is on their checked source graph.

The graph contains 676 `SyntheticGeometry` modules, 296 Cubical modules, 22 compiler primitive modules, the four clients, and five research modules. The latter are `SphericalThom`, `ThomSquare`, `Brunerie`, `AttachmentKernel` and `JamesStage`. All are generic in their mathematical inputs.

| Frozen source input | SHA-256 |
| --- | --- |
| BS³ and three doublings, 28 November | `ec6e85464920e284c08c332c2ad112074e05338337581b66c427c319e95c3e04` |
| Cubical Thom and suspension-kernel supplement | `d1119f4fc6f1bd399cffbc9f2e5bce19f2f42cec777169631844c621c646791a` |

The project sources carry the MIT license and the “Hopf library contributors” attribution. The nested distributions retain Cubical's notices, per-file exceptions, dependency pins and predecessor attribution.
