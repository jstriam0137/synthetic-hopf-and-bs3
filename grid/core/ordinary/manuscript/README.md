# Rocq manuscript supplements

These are separate additions to the checked uniform Hopf core. They are not
premises of its H-space or fibration construction.

| Namespace | Statements |
|---|---|
| `ChartChange` | Specified fibre-chart transport and composition equations |
| `QuaternionicAssociativity` | Associativity after 8-truncation, and the explicit remaining obstruction to an untruncated associator |
| `OctonionicIdentities` | Flexibility, left/right alternativity and the three unit-containing Moufang specializations |
| `HopfAttachment` | The attachment's additive integral cohomology groups and specified structural maps |

These results do not establish the full Moufang law, untruncated quaternionic
associativity for the chosen product, the integral cup-square/Hopf invariant,
or identification of the attachment with a classical projective plane.

Run on Linux/WSL, using the native output directory of the accepted optimized
Rocq core (the directory containing `project/`, `hott/` and `logs/receipt.json`):

```sh
ROCQ=/path/to/pinned/rocq python3 build.py /path/to/accepted/core --output /path/to/empty/output
```

The core source and object hashes, its twelve assumption reports and recursive
kernel evidence are verified before reuse. The 26 additional sources and client
are freshly compiled, then the combined 401-module closure is recursively
checked. This is a warm-core supplemental check, not a fresh timing of the entire
construction. `manifest.json` pins the required core source manifest, and
`core-proof-sources.json` preserves that inventory. The source-identity check
also records a canonical serialization digest separately from the exact
manifest-file digest; changing JSON key order does not change which proofs are
required.

In addition to the core's standard HoTT principles, the cohomology portion uses
the upstream classifying-space HIT constants. The external reports disclose
the actual sets. No additional project axiom or SProp backend is introduced.
The five sources under `hott-extra/` are unchanged selected Coq-HoTT sources;
the surrounding library retains their license and notices.

`migration.json` records the original frozen archive, module renames and source
hashes. The mathematical proof bodies are preserved under the renaming. Original
project contributions retain the library's MIT license.
