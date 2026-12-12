# Delooping the three-sphere

The ordinary HoTT and Cubical constructions give a connected pointed type with a specified pointed equivalence between its loop space and S³. The loop multiplication and associator are transported along this coordinate. The construction also gives the quaternionic projective tower and an induced octonionic multiplication and Hopf projection. The selected historical comparison identifies the chosen Cayley–Dickson quaternionic product with the delooping-induced one. An identification with the independent finite-grid product remains open.

| Result | Ordinary HoTT in Rocq | Cubical Agda |
| --- | --- | --- |
| Delooping and induced Hopf construction | [Reference client](rocq/review/Reference.v) | [Delooping client](agda/client/DeloopingHopfClient.agda) |
| Selected product and octonionic projection | [Selected client](rocq/review/Selected.v) | [Selected Hopf client](agda/client/SelectedHopfClient.agda) |
| Three successive doublings and marked projection | | [Third projection client](agda/client/ThirdProjectionClient.agda) |
| Lower projective and signed Hopf comparisons | [Tower and doubling client](supplements/lower-rocq/sources/supplement/TowerCayleyClient.v) | [Standard projective spaces](supplements/lower-agda/client/StandardProjectiveClient.agda) and [loop products](supplements/lower-agda/client/LoopProductClient.agda) |
| Thom cup-squares and critical suspension kernels | [Rocq supplements](supplements/rocq-thom/README.md) | [Cubical supplements](supplements/agda-thom/README.md) |
| First two stable stems with marked generators | [Rocq statements](supplements/rocq-stems/LowStems.v) | [Agda statements](../stable-stems/client/StableStemsThroughSeven.agda) |
| Maximal torus of BS³, its marked S² fibre and the quaternionic projective cell quotients | [Torus and cells supplement](supplements/torus-cells/README.md) | — |

## Reproduce a core build

Use a native Linux filesystem, including the Linux home directory inside WSL. The toolchain notes give the versions and describe the exact binary checks. [Toolchains](../TOOLCHAINS.md)

From `bs3/rocq/`, with the pinned opam switch active, run the following command with a fresh job directory.

```sh
python3 reproduce.py "$HOME/hopf-rocq-replay"
```

From `bs3/agda/`, run the matching Agda distribution. Its runtime directory holds the pinned executable and its primitive sources.

```sh
python3 build.py --runtime "$AGDA_RUNTIME"
```

The Rocq tree contains the 1,013 checked source files, including their universe instances. The Cubical tree includes the three-doubling public client. The versioned release downloads preserve the measured inputs and logs for both cores. The original project code is distributed under the MIT grant in the repository root. Some frozen packages record an earlier, pending licensing decision. The accompanying notice records the maintainer’s subsequent grant. [License and provenance](../NOTICE.md)
