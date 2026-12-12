# Ordinary Rocq BS³ release verification

The build uses Rocq 9.0.1, OCaml 4.14.2 and Coq-HoTT source revision `a030184c0bfc9d61f3bcd33c67660b800e106427`. The frozen package records executable hashes and includes the HoTT sources. Every Rocq source is compiled with `-noinit -indices-matter -disallow-sprop`. The independent command `rocq check -indices-matter -o -bytecode-compiler no` checks the seven public roots recursively. The driver reconciles the objects read by the checker with the source manifest, checks the kernel context, and compares both external clients' assumption reports with those of the verified predecessor. The tool-generated universe annotations are Gallina source. The verifier reconstructs those files from the pinned templates and fresh supplier signatures.

## Principles used by the external endpoints

The names below use the logical prefix `HoTT.`. The precise per-declaration reports and the complete context, including declarations in unused parts of imported libraries, are in the run logs.

| Library declarations following `HoTT.` | Mathematical content |
| --- | --- |
| `Types.Universe.Univalence`, `Types.Universe.isequiv_equiv_path`, `Axioms.Univalence.univalence_axiom` | The library packages univalence as a typeclass, with an instance giving the closed endpoint. Paths of types correspond to equivalences. |
| `Basics.Overture.Funext`, `Basics.Overture.isequiv_apD10`, `Types.Universe.Univalence_implies_Funext` | Function extensionality identifies a path of functions with its family of pointwise paths. The library supplies this principle in a univalent universe. |
| `Truncations.Core.Trunc.istrunc_truncation` | The truncation HIT has its specified truncation level. |
| `Colimits.GraphQuotient.GraphQuotient.gqglue`, `Colimits.GraphQuotient.GraphQuotient.GraphQuotient_ind_beta_gqglue` | The graph quotient has paths for edges and the corresponding path computation rule for its eliminator. |
| `Homotopy.ClassifyingSpace.ClassifyingSpace.bloop`, `bloop_pp`, `istrunc_ClassifyingSpace`, `ClassifyingSpace_ind_beta_bloop` in the same module | The classifying-space HIT of a discrete group is a 1-type. Its generating loops respect group multiplication, with the specified eliminator computation. |

The recursive checker reports additional *library declarations in the loaded environment*. These include the optional propositional resizing interface (`Basics.Overture.PropResizing` and `issmall_hprop`), two-sphere HIT constructors, and localization HIT rules. The external endpoint reports do not list them. The context also specifies predicative Set, disabled rewrite rules and no constants relying on type-in-type, unsafe recursion or assumed positivity. Use the full context and endpoint reports together when interpreting the receipts.

## Source and checker boundary

The source inspector (`inspect_sources.py` in the [core source archive](bs3-rocq-source.zip)) checks the actual compiled sources against the closure receipt, compares the HoTT files byte for byte with the supplied dependency, and scans the project files after masking comments and strings. In the first qualified-source candidate, three occurrences of `exact_no_check` submit already constructed terms without repeating an Ltac elaboration check. Each proof ends in `Defined`, is checked during ordinary compilation, and is submitted again to the independent checker. The term is given explicitly at each site. The source audit lists the occurrences for the particular release it inspected.

The remaining trust includes the ordinary Rocq kernel, the listed library primitives and their encodings, the standard checker and runtime, and the hardware. The external clients inspect actual declarations and their hypotheses. The manifest and the lexical scan support review and reproduction. They are finite checks and do not establish a general metatheorem about the kernel.
