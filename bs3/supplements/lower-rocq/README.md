# First complex projective stage and doubled circle

The external client `Lower.TowerCayleyClient` compares the circle Hopf family constructed by doubling with the signed Hopf line on the sphere, then with the path fibration of the first complex projective stage. Its `doubled_forward_degree` and `doubled_backward_degree` compute the winding of the doubled family's own meridian transports in its polar coordinates. The north-to-south winding is +1 and the south-to-north winding is −1. The sphere comparison uses the explicit domain equivalence `Lower.LowerComparison.comparison_on_S3`.

Extract the source ZIP and run `opam exec --switch=octo -- python3 verify.py` in its `lower-projective-rocq` directory on Linux with the pinned Rocq 9.0.1 toolchain. The compiler and checker binaries are hash pinned. The driver computes source dependencies, rebuilds them with SProp disabled, recursively checks the endpoint with the VM enabled, and audits the primitives and inductives. Full logs and resource measurements are written under `evidence/`.

The manifest identifies both input releases and every source by SHA-256. Licenses and attribution supplied by those releases are included in `notices/`. This supplement is for internal review under the source licensing decisions accompanying those inputs.
