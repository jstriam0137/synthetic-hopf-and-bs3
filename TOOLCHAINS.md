# Installing the proof assistants

The recorded laptop builds used x86-64 Linux under WSL2. Python 3.11 or newer works with the drivers. Install the toolchains before starting the timed proof builds. The public source archives include the Coq-HoTT or Cubical sources required by the corresponding proofs.

## Cubical Agda

Use the official Linux executable from **Agda v2.9.0-rc3**, commit `401135ce6525694bb9094159cecba77ddf115b73`. Its version banner says `2.9.0`. The release asset and its one executable were independently downloaded and hashed when preparing this guide. [Upstream release](https://github.com/agda/agda/releases/tag/v2.9.0-rc3)

Run the following from a fresh directory with `curl`, `tar`, `xz` and `sha256sum` available.

```sh
asset=Agda-v2.9.0-rc3-linux.tar.xz
curl -fL -o "$asset" "https://github.com/agda/agda/releases/download/v2.9.0-rc3/$asset"
echo "bde55ce6855fec13404e6837655b7a98d5174ae82e31525e17fc641dac742cc2  $asset" | sha256sum -c -
export AGDA_RUNTIME="$PWD/agda-runtime"
mkdir -p "$AGDA_RUNTIME/data"
tar -xJf "$asset" -C "$AGDA_RUNTIME" agda
export AGDA="$AGDA_RUNTIME/agda"
echo "bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49  $AGDA" | sha256sum -c -
export XDG_DATA_HOME="$AGDA_RUNTIME/data"
"$AGDA" --setup
"$AGDA" --version
"$AGDA" --print-agda-data-dir
```

The last command should print `$AGDA_RUNTIME/data/agda/2.9.0` with the absolute path expanded. Running this setup on fresh storage reproduced all 22 primitive source hashes used by the BS³ three-doubling closure. Keep these environment settings in the shell that launches the builds. The grid sources pin Cubical 0.9 at `c37782bb4e382dc41035e0970409a0c17b55e6ce`. The BS³ drivers also validate source-level manifests. [Cubical sources](https://github.com/agda/cubical/tree/c37782bb4e382dc41035e0970409a0c17b55e6ce)

## Ordinary-HoTT Rocq

Both branches use **Rocq 9.0.1 with OCaml 4.14.2**. They pin different Linux builds of the executables. The frozen drivers verify the bytes of `rocq`, `rocqchk` and `rocqworker`. Compiler configuration, installation paths and native system dependencies can affect those bytes. The published sources and installation recipes establish the versions and options. Reproduction of the exact executable hashes on an independent machine is still unverified. [Rocq 9.0.1 source release](https://github.com/rocq-prover/rocq/releases/tag/V9.0.1) · [Upstream opam instructions](https://rocq-prover.org/docs/using-opam)

| Branch | Recorded installation |
| --- | --- |
| Grid | Direct source builds of OCaml 4.14.2, findlib 1.9.8, Zarith 1.14 and Dune 3.23.1. The Rocq build used `make dunestrap` and `dune build -j 3 --profile release --only-packages rocq-runtime,rocq-core @install`. The distributed pins specify upstream tarballs, SHA-256 digests, Coq-HoTT V9.1 commit `a030184c0bfc9d61f3bcd33c67660b800e106427` and the expected executable hashes. [Source pins](grid/core/ordinary/rocq/toolchain-pins.json) · [Executable pins](grid/core/ordinary/rocq/compiler-pins.json) |
| BS³ | An opam switch with Flambda-enabled OCaml, Rocq core/runtime 9.0.1 and standard library 9.0.0. In the core release's `bs3-rocq-source.zip`, `manifest/toolchain.txt` gives the package versions and `manifest/inputs.json` gives the three executable hashes. |

For a version-matched BS³ installation, start with initialized opam 2.1 or newer on Linux. The commands below select the main package versions from the recorded switch. Building opam packages also requires the usual native build dependencies, including a C compiler, GNU Make, pkg-config and GMP development headers.

```sh
opam switch create synthetic-hopf --packages=ocaml-variants.4.14.2+options,ocaml-option-flambda.1
eval "$(opam env --switch=synthetic-hopf --set-switch)"
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install dune.3.23.1 ocamlfind.1.9.8 zarith.1.14 rocq-runtime.9.0.1 rocq-core.9.0.1 rocq-stdlib.9.0.0
rocq --version
ocamlopt -config-var flambda
```

For a quick byte-identity test, extract the BS³ core release's inner `bs3-rocq-source.zip` and run this command from its extracted directory. A successful preflight verifies the package and compiler pins. Proof compilation and recursive checking follow in the core build described in the release README.

```sh
python3 -B verify_inputs.py --compiler "$(command -v rocq)" .
```

### Checking BS³ with a locally built Rocq 9.0.1

An independent installation can compile the browsable BS³ sources and run the ordinary stock checker directly. The following commands start in the repository's [BS³ Rocq source directory](bs3/rocq/). Its `_CoqProject` retains the recorded source names, load paths and the flags `-noinit -indices-matter -disallow-sprop`. The kernel command uses the seven roots from the laptop receipt.

```sh
rocq makefile -f _CoqProject -o Makefile
make -j2
rocq check -indices-matter -o -bytecode-compiler no \
  -Q br Octonionic -R hott HoTT -Q local '' -Q review External059 \
  CDSelectedNullhomotopy CDSelectedOctonionicHopf QuaternionicConsequences \
  SyntheticS3Delooping External059.Reference External059.Selected SmallPolarOrbit
```

This route produces a local compilation and recursive check on the reader's toolchain. The release receipt additionally covers the compiler pins, fresh source and object manifests, assumption audits, timing and memory measurements. When reporting an independent run, record which route you used and the executable hashes.
