# Three Cayley–Dickson doublings in Cubical Agda

`SelectedThirdDouble.agreement` identifies the entire marked final stage with the selected construction. Its projection `SelectedThirdDouble.projection-agrees` is a path of pointed maps from the 15-sphere to the 8-sphere. The spherical input in the last doubling is `IteratedLowerDouble.sphere-product i1`. The preceding join product comes from `IteratedLowerDouble.next-product` and the first circle is obtained by doubling the sign sphere. The selected BS³ comparison supplies the actual product and associator histories used by the last doubling.

A dependent interval parameter in `MarkedFinalDouble.Along.With` carries both quaternionic units, the comparison with loops and the associator. Applying the established octonionic construction throughout gives one path of records. Its fields include the octonionic operation and two units, family, north marking, pointed total-space equivalence, pointed projection, pointed base-fibre equivalence and the merely equivalent general fibres. `ThirdProjectionClient` checks their types in a separate import.

This internal source package includes both base packages' public roots, the lower projective client and all three new roots. From the extracted directory run `python3 build.py --runtime /path/to/agda/runtime` under Linux. The compiler, Cubical and module pins, order and engineering flags are in `manifest.json`. Its independent cold timing belongs to the receipt produced by this invocation. The original 28 November scoped warm third-doubling run took 59.793 seconds with 1,355 modules in the typed client closure.

# Synthetic BS³, selected quaternionic multiplication and the induced Hopf projections

This internal source snapshot contains the one-level safe Cubical Agda BS³ core, its selected quaternionic multiplication comparison, the retained public imports used by the checkpoint-059 build, and the reached portion of the pinned Cubical library. Project redistribution and upstream attribution follow the decisions and notices in `notices/`.

Use Linux or WSL with the pinned Agda runtime. The runtime directory contains the `agda` executable and its normal `data` directory. Run from the unpacked source directory:

```sh
python3 build.py --runtime /path/to/agda/runtime
```

The driver creates a private source-only project and Cubical tree, verifies source and compiler hashes, runs one compiler at a time, compiles the external clients, compares the exact reached dependency closure to `manifest.json`, and audits the actual sources. New timings, full logs, module graphs, resource samples, and the foundations inventory appear in `runs/`. Toolchain installation is separate. The compiler's standard Cubical primitives and the reviewed upstream primitive façade are part of the trust boundary.

The selected closed import and its two external clients use the GHC runtime's compacting collector, `-c`, within the same 5,120 MiB heap limit. All roots use Agda's safe Cubical checker. The compiler command and collector choice are recorded for each root.

## Public comparisons

* `SyntheticGeometry.BS3.Closed` provides the pointed `Ω BS³ ≃∙ S³` coordinate and the pointed identification of the quaternionic projective limit with BS³. Its `Octonion` module supplies an operation on `S₊ 7`, its unit homotopies and its Hopf family.
* `SyntheticGeometry.BS3.Selected.Closed` compares the chosen original quaternionic operation with loop concatenation at the exported coordinate. It uses the complete carrier profile and central-frame calibration to construct `evaluation`, then `projected-product`, `product`, `attaching-null` and `multiplication-agrees`. Its public `associate` proves associativity of `HopfStage.sphere3-multiply`. Its `octonion-product` and `projection` are the constructions induced by that actual comparison.
* `DeloopingHopfClient` and `SelectedHopfClient` each require a pointed total-space equivalence with `S₊∙ 15`, a pointed projection to `S₊∙ 8`, and a pointed equivalence of the north-pole fibre with `S₊∙ 7`. The equivalence of each arbitrary fibre with `S₊ 7` is propositionally truncated. `ScalarClients` specifies the eight native/scalar boundary equalities. `Selected059Client` requires the four closed selected-product declarations.

`manifest.json` records the source versions, exact compiler pin, original checkpoint hash and build order. The run receipt gives the measured scope. This supplement concerns the newer BS³ and selected-product route.
