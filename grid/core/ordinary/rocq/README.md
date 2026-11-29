# Synthetic Hopf fibrations in Coq-HoTT

The public interface is [Spheres/Hopf.v](project/Spheres/Hopf.v), under
`SyntheticHopf`. [The external client](client/HopfSpheresClient.v) checks the
real, complex, quaternionic and octonionic contracts against standard spheres.

On Linux or WSL with Python 3.10 or later:

```sh
ROCQ=/path/to/pinned/rocq python3 build.py --jobs 6 --work-parent /path/to/builds
```

Use Rocq 9.0.1 as identified by `compiler-pins.json`. The selected Coq-HoTT V9.1
sources are included under `hott/`; all proof-source hashes are in `proofs.json`.
The driver starts from source and includes the independent client, recursive
kernel check, source audit and assumption audit. Every compile uses
`-noinit -indices-matter -disallow-sprop`. `_CoqProject` records these essential
flags; the Python driver is the validated build entry point.

An accepted run must pass all checks in less than 7,200 seconds. Failed proof
checks or timing acceptance produce a nonzero exit. `logs/receipt.json` separates
proof validity from timing. Compiler installation is outside the measured scope.

See [API](../docs/API.md), [foundations](../docs/FOUNDATIONS.md),
[exposition](../docs/MANUSCRIPT.md), and [status](../STATUS.md). New evidence is in
`../validation/`, original evidence in `../frozen/`. Optional manuscript
supplements remain in their frozen package and are outside this renamed core.

Original contributions are MIT-licensed. Vendored and adapted work retains its
licenses and credits in `notices/` and [third-party notices](../THIRD-PARTY-NOTICES.md).
