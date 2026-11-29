# License and attribution scope

The root MIT license covers original project contributions and the new migration
tools/documentation, following the user's selected license. It does not replace
upstream notices or enlarge permissions on imported material.

- `rocq/hott/` is the selected Coq-HoTT source closure. Its BSD two-clause
  license, individual-file exception and credits are preserved under
  `rocq/notices/Coq-HoTT-LICENSE.txt` and `Coq-HoTT-CREDITS.txt`.
  The additional Coq-HoTT sources in the optional supplement's `hott-extra/`
  retain these same notices; they are not relicensed as project contributions.
- `agda/dependencies/cubical/` preserves the Cubical license. Adapted Cubical
  results retain the attribution present in their original source; the
  library's license is not replaced by the project notice.
- Earlier project notices remain under `rocq/notices/` and `agda/notices/`.
  The frozen archives retain the full delivered notices and provenance.
- `docs/upstream/` contains upstream contribution guidance for review; its
  URLs, commit identifiers and hashes are recorded alongside it. These files
  are reference material, not newly authored project policy.

Renaming a definition does not imply original authorship of its proof. A future
upstream submission should check source-level attribution for every adapted
helper as well as the project-level bibliography. The bibliography distinguishes
conceptual background from formal theorems actually imported by the proof.
