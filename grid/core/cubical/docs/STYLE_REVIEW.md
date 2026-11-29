# Upstream conventions and migration scope

The pinned Cubical `CONTRIBUTING.md` and `NAMING.md`, and the pinned Coq-HoTT
`STYLE.md`, are preserved in `upstream/` with URLs and hashes. HTTP checks of
`AGENTS.md` at the root of both pinned commits returned 404. The more recent
Coq-HoTT checkout already on this machine does contain `AGENTS.md`; it was read,
including its instruction to consult the style guide and preserve the project
build flags. It does not require changing a checked dependency version merely
to reorganize a separate downstream library.

The relevant upstream guidance is:

| Area | Convention adopted here |
|---|---|
| Organization | Separate general foundations, algebra, geometry, coherent sections, carriers, homotopy and concrete spheres; external clients remain separate. |
| Names | Descriptive module paths; no C150/C151/C152 checkpoint namespaces. Mathematical rank/height numbers remain. Rocq's historical 151/152 declaration suffixes are removed. |
| Rocq public API | Lowercase names with underscores, `equiv_` names for equivalence objects and `isequiv_` for translation predicates, separately named multiplication and coherence. |
| Cubical names | Preserve existing Type/term capitalization and camelCase conventions; replace historical package labels with subject namespaces. |
| Universes and binders | Keep the proved universe instances, inferred arguments and conventional mathematical binders. Do not alter them just to shorten a declaration. |
| Computation | Preserve transparent/opaque boundaries and record eta behavior; both can affect dependent consumers. |
| Documentation | Explain the main theorem, glossary, producer relationships, foundations, build scope and references. Preserve source attribution and licenses. |
| Checking | Use source-only downstream drivers, fresh external clients and the recursive Rocq checker. No need to claim that the entire upstream repositories' test suites were run. |

This is a downstream library migration, **not an assertion of upstream PR
readiness**. Remaining editorial work includes:

1. Replace residual historical vocabulary in deep helper declarations after
   scope-aware review. The checked mapping currently covers all module paths,
   the public Rocq API and checkpoint-suffixed declarations, not every local name.
2. Split long Agda module parameter lists at safe layout boundaries; most long
   Rocq lines are explicit universe applications. Never remove those arguments
   without checking their role.
3. Unwrap prose paragraphs in Rocq comments as recommended by Coq-HoTT; distinguish
   prose from displayed code and lists. Put new references at the appropriate
   source-level entry points after the current proof snapshot is validated.
4. Review implicit parameters, public re-exports and local helpers one module at
   a time. Existing public imports are often part of the staged interface.
5. Review general-purpose aggregate modules beyond the existing public sphere
   interfaces. The final separate Dune build passed (371 objects, 1467.991 seconds).
   The audited Python
   drivers remain the reproducibility and recursive-check interface.
6. Review the optional supplement interfaces and generic helper placement before
   upstream submission. Their renamed sources have passed a separate check over
   the accepted renamed Rocq core and are published under `supplements/rocq/`.
   Their additional HIT assumptions and validation scope are not part of the
   core's eight-constant acceptance claim. See `SUPPLEMENTS.md`.

The general machinery is retained, including intermediate stages and reusable
comparison lemmas. No file is deleted solely because the endpoint does not
make its independent mathematical usefulness obvious.
