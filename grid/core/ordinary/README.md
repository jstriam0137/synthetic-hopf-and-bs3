# Ordinary synthetic Hopf constructions

The four public declarations use the same finite carrier construction and Hopf assembly.
The supplementary manuscript interfaces cover chart transport, quaternionic
associativity through 8-truncation, several octonionic laws, and additive
integral cohomology of the projective attachment. Their precise statements
and limits appear in the two component guides. [Rocq](rocq/README.md) · [Manuscript](manuscript/README.md) · [Producers](rocq/PRODUCERS.md)

## Reproduction

Use the pinned Rocq 9.0.1 executable and Python 3.10 or newer in Linux or WSL.
The work parent must exist. Both commands create a fresh workspace. The first
includes the original manuscript supplement on one clock.

```sh
mkdir -p runs
export ROCQ=/absolute/path/to/the/pinned/bin/rocq
python3 build_with_manuscript.py rocq manuscript --work-parent runs --jobs 6
```

The comparable four-case core command is `python3 rocq/build.py --work-parent runs --jobs 6`.
The compiler installation is excluded. All library and project proof dependencies
are supplied as source. The core client and all 26 additional proof sources are
included. [Core pins](rocq/toolchain-pins.json) · [Compiler hashes](rocq/compiler-pins.json) · [License](LICENSE) · [Credits](THIRD-PARTY-NOTICES.md)

The API, foundations and manuscript documents are the original shared library guides.
Their Cubical links refer to the separately distributed companion library.
[Selected results and timings](STATUS.md)
