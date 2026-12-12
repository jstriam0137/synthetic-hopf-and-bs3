# Synthetic Hopf fibrations in Cubical Agda

For this optimization checkout, use the [bounded checker](../../../../OPTIMIZATION.md) and register the [shared Hopf library](../../../shared/README.md) with the branch library. The original build command below checks the frozen release layout and hashes.

The public interface is [Hopf.Spheres.HopfSpheres](src/Hopf/Spheres/HopfSpheres.agda).
Five clients under `client/Hopf/Tests/` check the real, complex, quaternionic and
octonionic cases and combined interface. The disconnected real case uses the same
finite multiplication, with direct finite division proofs.

On Linux or WSL with Python 3.10 or later:

```sh
AGDA=/path/to/pinned/agda python3 build.py
```

Use Agda 2.9.0-rc3 and Cubical 0.9 at
`c37782bb4e382dc41035e0970409a0c17b55e6ce`. The manifest pins the compiler,
builtins and distributed files. The driver rejects interfaces in the source
package, starts fresh, checks dependencies and project sources, compiles the
clients, verifies the actual import graph, and audits transitive sources. It
uses at most three workers, with an 8 GiB heap per compiler. Compiler installation
is outside the measured scope; acceptance requires less than two hours total.

`evidence/inventory.json` and `evidence/compiler-graph.dot` are renamed inventory
and scheduling inputs from the baseline, **not new compilation evidence**.
New receipts belong to `../validation/`; originals are in `../frozen/`.
`synthetic-hopf.agda-lib` supports editor registration; the pinned Python driver
remains the reproducibility entry point.

The project uses safe cubical facilities with no project postulate, two-level
dimension type or equality reflection. The standard interval/partial-element
machinery and the library's `Sub` wrapper are disclosed in the foundations audit.

See [API](../docs/API.md), [foundations](../docs/FOUNDATIONS.md),
[exposition](../docs/MANUSCRIPT.md), and [status](../STATUS.md). Original
contributions are MIT-licensed. Vendored and adapted work retains its licenses
and credits in `notices/`, `dependencies/cubical/` and
[third-party notices](../THIRD-PARTY-NOTICES.md).
