# Licensing and attribution decision

This file records the grants actually present in the recovered sources. It
does not assign a license to material whose copyright holder has not given
one. The internal checkpoint preserves the received source and its provenance.

| Material | Evidence | Packaging decision |
| --- | --- | --- |
| Original uniform Hopf contributions | Uniform package `LICENSE`: MIT, copyright 2026 Hopf library contributors | Preserve this exact license and existing source notices in the uniform packages. This notice does not license the separate BS3 package. |
| Coq-HoTT dependency | Retained `notices/Coq-HoTT-LICENSE.txt`: BSD-2-Clause, subject to notices in individual files | Preserve the notice and any per-file notices; keep the dependency separate from the new project sources. |
| Pinned Cubical dependency | Native Agda packages `dependencies/cubical/LICENSE`: MIT with per-file exceptions | Preserve the complete license, source headers, commit pin and `LICENSE-INVENTORY.json` of explicit per-file identifiers. |
| `Cubical/Tactics/Reflection.agda` | The pinned file carries `SPDX-License-Identifier: BSD-3-Clause` and identifies adaptation from 1Lab | Keep that header and the exception visible; do not label the entire dependency MIT-only. |
| Received BS3 Rocq source and native ports derived from it, including separated generic modules | The original received archive and handoff contain no BS3 license grant or usable copyright attribution | Internal review package only until the copyright holder and permission are supplied. Do not apply the uniform project's MIT notice to these files. |

The missing BS3 decision is concrete: identify the copyright holder(s) and
their preferred attribution, and confirm permission to distribute the BS3
source and these native ports under MIT (the proposed choice), or provide
the existing applicable license. Once confirmed, add the exact grant and
attribution to the standalone BS3 package and regenerate its manifest. That
metadata operation does not require changing the proved constructions. Separating
the generic connected-cover, descent and cellular modules into their own package
does not create a new grant: that package retains the same source-provenance
and attribution caveat until the applicable copyright permission is confirmed.

No external publication or maintainer message has been sent. Public upstream
submission remains distinct from preparing a local, reproducible package.

## Primary references

- Pinned license texts and per-file headers above are authoritative for the
  archived bytes.
- [Cubical repository](https://github.com/agda/cubical) and its
  [license](https://github.com/agda/cubical/blob/master/LICENSE).
- [Coq-HoTT repository](https://github.com/HoTT/Coq-HoTT) and its
  [license](https://github.com/HoTT/Coq-HoTT/blob/master/LICENSE.txt).

This decision covers the package family; dependency notices are included
in the package that actually contains those dependency sources.

The original archive identity and SHA-256 are recorded in the package-local
`provenance/source-provenance.json`; restoration and runtime verification are
recorded in `provenance/continuation-restoration.json` and
`provenance/continuation-toolchains.json`. Original command paths and archive
identifiers in those historical records are retained as provenance, not as
paths required to rebuild the relocated package.

## Reviewable proposed grant

`BS3-LICENSE-PROPOSED.txt` contains the complete proposed MIT text with an explicit copyright-holder placeholder and a notice that it is not an effective grant. Finalization requires the holder names and authorization for the received BS3 source and derived ports. No new grant has been inferred from this proposal or from the act of preparing a package.
