# Shared synthetic Hopf source package

`src/Hopf/` is the canonical source for modules used by both the uniform Hopf
construction and the Hopf-invariant-one supplement. The package imports no
branch-local module. The uniform grid and Hopf-invariant-one trees previously carried identical
copies of 491 modules. Their import names are unchanged. Of the shared files,
434 match the previous copies byte for byte and 57 include subsequent edits.
See the [migration guide](../../CONSOLIDATION.md) before importing internal lemmas.

Register `synthetic-hopf-shared.agda-lib` with the branch library and that
branch's pinned Cubical 0.9 library. The repository's
[bounded checker](../../OPTIMIZATION.md) selects the registry and also supports
clean source-only staging. Native interfaces live under this package's
`_build/` directory; Agda validates them against the active source closure.

Original source licenses and attribution remain in the repository's
[license](../../LICENSE), [notice](../../NOTICE.md), the branch notices and each
source's retained comments. This package introduces no new mathematical axioms,
compiler extensions or vendor-library edits.
