# Rocq supplements to the synthetic delooping of the three-sphere

The three external clients apply to the projections and the marked multiplication produced by the ordinary-HoTT BS³ construction. Each row gives a file inside `sources.zip`.

| File | Results |
| --- | --- |
| `laws/CheckReusableConsequences.v` | Flexibility and the two alternative laws, marked unit faces, family readback, nullity of the indicated defects, connectivity of the Cayley line and restriction to it |
| `additive/CheckCayleyCohomology.v` | Additive integral cohomology of the Cayley plane, with the three nonzero groups in degrees 0, 8 and 16 |
| `client/BS3SphericalConsequences.v` | Integral Thom cup-squares and generators for the quaternionic and octonionic projections, and their critical suspension kernels |

The signs in the cup-square computations use the Thom bases in the sources. Comparison with independently oriented classical generators, and stable orders 24 and 240, are separate research questions.

The checked sources are available in the [source tree](source/). The three public clients expose the [transferred laws](source/laws/CheckReusableConsequences.v), [additive Cayley-plane groups](source/additive/CheckCayleyCohomology.v) and [Thom squares and suspension kernels](source/client/BS3SphericalConsequences.v). The [manifest](source/manifest.json) records the hashes of the 38 supplemental inputs. The source ZIP alongside the build driver preserves the exact input expected by the replay.

## Build from source

Use Linux or WSL with Python 3.11 or later, bash, opam, the pinned Rocq 9.0.1 toolchain and OCaml 4.14.2. The core release documents the exact binary and dependency pins. Download the companion release asset `bs3-ordinary-rocq-9.0.1-20261129-verified.zip`. Extract its member `bs3-rocq-source.zip` into the same directory as this README, `build.py`, `replay.py` and `sources.zip`.

```sh
unzip -p /path/to/bs3-ordinary-rocq-9.0.1-20261129-verified.zip bs3-rocq-source.zip > bs3-rocq-source.zip
python3 -B build.py bs3-rocq-source.zip ./fresh-build
```

Choose a fresh build directory. The driver uses the active opam switch. To select a particular installed switch, append `--switch NAME`. To verify the compiler and archive pins first, append `--preflight`. The full command compiles the core and all 38 supplemental sources and runs both stock recursive kernel checks. For browsing, extract `sources.zip` into a separate directory and open the three files above. All third-party notices from the supplementary sources are in its `notices/` directory.

## Verification

On 29 November 2026 the core completed its separate laptop replay in 4,432.24 seconds. The downstream job then compiled all 38 supplemental modules against the verified core and recursively checked its 1,048-object closure in 2,780.63 seconds including compilation. The downstream job recorded 3,627,436 KiB peak aggregate resident memory and 4,676 KiB peak process swap. The independently observed upper bound over these separately scheduled jobs was 7,237.36 seconds. A continuous sub-two-hour core-plus-supplements build remains unverified.

The downstream log covers 1,010 imported core objects and 38 newly compiled objects. The driver verified the complete set of interned objects, inspected the kernel context and extracted the assumption reports for all 26 exported declarations. The stock checker ran recursively with `-indices-matter -bytecode-compiler no`. Project compilation used `-disallow-sprop`. The core release's foundations report documents the HoTT primitives. The exact kernel-wide and per-declaration reports are preserved separately in `evidence.zip`.

The [recorded receipt](receipt.json) gives the exact timings and pins. The release asset `bs3-ordinary-rocq-supplements-20261129.zip` also carries `evidence.zip` with the complete original logs, commands, resource samples, object manifest and endpoint assumptions. It includes the observed cross-job interval and a digest list for all packaged files. Absolute paths in the logs identify files on the validation machine. The reproduction command chooses its own paths.
