# Foundations and acceptance boundary

The four-case endpoints use the same foundational boundary as the frozen
independent audit. Renaming is not a new proof that a compiler or its theory is
consistent, and this package does not claim a general erasure/conservativity
theorem from Cubical Agda to book-HoTT.

Rocq compiles with `-noinit -indices-matter -disallow-sprop`. The external client
prints assumptions for all four specialized Hopf endpoints, the raw operation,
both divisions, the H-space, unit coherence, projection, clutching and fibres.
The recursively checked endpoint assumptions are the upstream constants:

- `Funext`, `isequiv_apD10`;
- `Univalence`, `isequiv_equiv_path`, `Univalence_implies_Funext`;
- graph-quotient `gqglue` and `GraphQuotient_ind_beta_gqglue`;
- truncation's `istrunc_truncation`.

These are the standard Coq-HoTT encodings of univalence/extensionality and the
required higher inductive constructions. No project admission, SProp backend,
global UIP, unsafe cast or disabled universe/positivity/guard checking is
permitted. The driver preserves the source inventory, external reports and
recursive kernel context rather than checking only a hand-written allowlist
of source strings.

Agda uses `--safe --cubical`, its pinned builtin modules and the pinned Cubical
library. Standard partial-element/subtype primitives mention `SSet`; this is
part of Cubical Agda, not the removed project two-level dimension indexing.
The project's inductive `Identity` has a proved isomorphism with cubical paths.
No project postulates, rewrite axioms, unsolved metas or termination overrides
are accepted. The graph/source audit distinguishes compiler builtins from
project and library modules. The transitive compiler graph is checked against
the source inventory, including all five independent clients.

The optional Rocq cohomology supplement has additional upstream classifying-space
HIT primitives. It is preserved separately and is not silently included in the
eight-constant core assumption statement. Its exact scope and evidence are in
the frozen supplement archive and `OPTIONAL-MANUSCRIPT.md`.

The source-only drivers start fresh project/dependency trees. Installed compiler
runtime and builtin support are part of the trusted toolchain. Both drivers
enforce binary hashes; the timing criterion is separate from proof validity.
An exit code alone is not a substitute for inspecting the terminal receipt and
its binding to the distributed sources.
