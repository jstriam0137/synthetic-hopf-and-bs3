# Synthetic BS³ and its induced Hopf fibrations

This ordinary Coq-HoTT development constructs a connected pointed delooping of S³, the quaternionic projective tower, and the induced octonionic Hopf fibration. It also compares the selected historical quaternionic product to the loop multiplication. Two external Rocq clients check the types and assumptions of the closed endpoints. The comparison with the independent four-case grid product remains open.

| Start here | Declaration |
| --- | --- |
| Connected pointed delooping and its loop coordinate | `SyntheticS3Delooping.construction` |
| Induced multiplication, coherence and projective tower | `QuaternionicConsequences.multiply`, `associator`, `HP_infinity_equiv` in the same module |
| Octonionic Hopf projection and pointed fibre | `QuaternionicConsequences.octonionic_projection`, `QuaternionicConsequences.octonionic_fiber` |
| Selected historical comparison | `CDSelectedNullhomotopy.multiplication_agrees` |

From this directory run `python3 reproduce.py NEW_JOB_DIRECTORY` on Linux or WSL with Python 3.11+ and the pinned Rocq 9.0.1 opam switch (`OPAMSWITCH` defaults to `octo`). The runner verifies the published source hashes, materializes the frozen input under `NEW_JOB_DIRECTORY/build-input/rocq/package/`, and invokes its original build command. The source archive supplies the Coq-HoTT dependency. Use `NEW_JOB_DIRECTORY/replay/build/source/` for subsequent imports, with the loadpath printed in the replay's `build/steps.json`. The [reference client](review/Reference.v) and [selected comparison client](review/Selected.v) are independent usage examples. The [toolchain guide](../../TOOLCHAINS.md) also gives a stock recursive check for this browsable checkout.

The full replay inspects the source manifest, starts from fresh sources, compiles all project and library dependencies with SProp disabled, and runs the unmodified standalone recursive checker with VM conversion disabled on all seven roots. It compares the source/object closure and public assumption reports to their manifests. `complete-replay.json` records the result of that entire command and its time. Individual logs and resource samples remain under `build/`. Kernel checking is part of release verification. Applications may import the resulting compiled library.

The optimized sources use direct references in the selected comparison to avoid repeatedly copying predecessor signatures. The frozen build archive contains `manifest/qualification.json` and documents the changed sources relative to the previous verified build. The MIT license and provenance notice cover the project contributions. Third-party notices accompany the dependency sources.
