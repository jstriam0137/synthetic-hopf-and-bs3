# Reproducing the builds

The two package drivers use preinstalled compilers on Linux or WSL. They copy
all project and selected dependency proof sources to a fresh directory and keep
their logs. The bundled selected dependency closures are sufficient for the
advertised endpoints; they are not full upstream repository distributions.

| Item | Pinned version or identity |
|---|---|
| Rocq | 9.0.1; OCaml 4.14.2 |
| Coq-HoTT | V9.1, commit `a030184c0bfc9d61f3bcd33c67660b800e106427` |
| Agda | 2.9.0-rc3; compiler SHA-256 in `agda/manifest.json` |
| Cubical | 0.9, commit `c37782bb4e382dc41035e0970409a0c17b55e6ce` |
| Python | 3.10 or later, standard library only |

Rocq's component archive URLs and hashes are in `rocq/toolchain-pins.json`.
`rocq/compiler-pins.json` records executable hashes. Agda's manifest separately
pins its installed primitive source closure. The binary hashes identify the
benchmark toolchains exactly: a locally rebuilt compiler can have a different
binary hash despite the same version. Such a binary requires a separately
recorded validation profile; editing the hash must not be presented as having
reproduced the original benchmark environment.

The proof source distribution does not contain compiler binaries. Ordinary
library development can use a compatible compiler and the project namespaces,
but that is distinct from the pinned acceptance measurements. No compatibility
claim for other versions is made by the receipts in this package.

## Acceptance commands

Run from the extracted library root:

```sh
ROCQ=/absolute/path/to/rocq python3 rocq/build.py --jobs 6 --work-parent /absolute/build/directory
AGDA=/absolute/path/to/agda python3 agda/build.py
```

The work directory must exist. Agda honors the operating system's temporary
directory convention; setting `TMPDIR` before starting the driver chooses its
build volume. A Linux-native directory avoids the overhead of WSL-mounted
Windows source paths. Output directories are kept after success or failure.

The Rocq build uses six workers and includes recursive kernel validation. Agda
uses three workers with 8 GiB heap ceilings. Peak RSS is measured over each
driver's descendant processes; the heap ceiling is not an RSS guarantee.
See the individual receipts for actual CPU, elapsed time, RSS and swap. Running
both languages concurrently is explicitly recorded for the migration validation;
these timings are not an isolated benchmark of language performance.

## Normal Rocq development build

The new Dune configuration uses Rocq language 0.11 (Dune 3.21 or later), with
the Rocq 9 command-line tools on `PATH`. From `rocq/`, run `dune build -j 2 @all`.
It builds the vendored `HoTT` theory, the `SyntheticHopf` project theory and the
`Independent` external client. Automatic Corelib prelude import is disabled
through `(stdlib no)`; `-noinit -indices-matter -disallow-sprop` remain explicit.
This syntax follows [Dune's Rocq build language](https://dune.readthedocs.io/en/stable/rocq.html)
at language 0.11; newer language versions rename the no-Corelib option.

The separate Dune check is recorded in `BUILD_BINDING.json` and `validation/`.
A plain Dune compile is not the recursive audit or timed acceptance test; use
the pinned Python driver for those. The initial legacy Coq-language configuration
was rejected because this installation exposes `rocq`, not `coqc`; it was
replaced with native Rocq-language support without changing any proof source.
The release binding also compares the Dune run's original proof sources and
configuration with the distribution. Its `source-binding.json` and copied
configuration are preserved alongside the log; generated `_build` copies are
excluded from that comparison and from source distributions.

## Interpreting a release

`PACKAGE_SHA256.json` lists every archived file except that manifest itself.
The adjacent `.zip.sha256` file hashes the complete ZIP. `BUILD_BINDING.json`
compares the distributed proof sources and Python controls with the immutable
native validation copies. Documentation and scheduling metadata differences
are listed, so a post-build packaging edit cannot silently inherit a broader
validation claim. The original manifests used by the compiler are preserved in
`checked-source-snapshot.tar.gz` archives alongside successful validation logs.
These exact build-input archives preserve their original scheduling metadata and
source hashes. The collection also retains the new receipts and source audits.

Only a `validated` archive has both current four-case runs accepted. A
`candidate` archive is a usable source checkpoint whose outstanding checks must
still be inspected. The original accepted builds remain under `frozen/` in
either kind of archive. Optional Rocq supplements are published under
`supplements/rocq/`, with their own build instructions and separate validation
scope. Their original successful joint build also remains frozen.
