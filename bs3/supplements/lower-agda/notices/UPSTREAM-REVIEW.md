# Upstream review preparation

The package layout preserves existing theorem statements, chosen maps and
computation paths. It uses small public roots and compiler-derived source
closures. Upstream acceptance and agreement on a contribution form are
separate from successful checking with the pinned runtime.

## Contribution units

| Unit | Suggested review boundary | Dependency policy |
| --- | --- | --- |
| Connected covers and descent | `ConnectedCover`, `ConnectedTruncated`, `Descent`, related generic bundle lemmas | Generic type-theoretic inputs; no octahedral geometry |
| Cellular realization and finite dimension | Realization, towers, products, dimension fibrations, Mayer–Vietoris and cohomological contraction | Keep geometric instances outside the generic layer |
| Finite octahedral geometry | Signed flags, physical charts, complete marked agreement | Preserve current chart and path conventions explicitly |
| Actual BS3 and projective consequences | `SyntheticS3Delooping`, `QuaternionicConsequences`, `Closed` | Small closed roots built from the reviewed layers |
| Selected original-product comparison | Two complete producers and `Selected.Closed` | Separate supplement; exact selected variant and fixed inverse |
| Uniform factory revision | Fourteen revision modules, actual arithmetic unit translations and core endpoint | No independent spherical probes; original raw product retained |
| Finite associator extension | Repaired spatial matching and finite associator clients | Separate large closure and recursive verification receipt |

These boundaries are review units within the standalone packages. No
unreviewed global rename or change to upstream namespace layout is implied.

## Conventions and performance

The pinned Cubical contribution guidance requests small self-contained
changes, clear names, universe polymorphism, private local helpers,
copattern definitions for records, limited public re-exports and attention
to checking cost. Its naming guide generally prefers camelCase and explicit
Iso/Equiv/Path naming. Existing project names are preserved for this release;
any migration should retain compatibility aliases and be reviewed separately.

Fresh source-only receipts record individual staged wall-clock times, exact
compiler and dependency pins, source membership and zero externally seeded
interfaces. Reused interfaces in development checks are explicitly reported
as incremental. Unaccepted experimental height files are excluded from
production dependency closures.

The archived source is pinned to Agda 2.9.0-rc3 and Cubical commit
`c37782bb4e382dc41035e0970409a0c17b55e6ce`. The current retrieved Cubical
README lists Agda 2.8.0 for v0.9 and current master. Therefore the pinned
2.9.0-rc3 proof acceptance is not a claim of acceptance on upstream's
supported compiler matrix. That compatibility gate must be recorded as
pending until run on the intended target revision/toolchain.

For Rocq, the retained build uses 9.0.1 with OCaml 4.14.2 and the required
`-noinit -indices-matter` flags, plus project `-disallow-sprop`. Preserve
the eight-name exported-term assumption reports of the larger public API
separately from the full imported-module kernel context. The standalone
four-case core's retained recursive context lists fourteen upstream axiom
names; `KERNEL-CONTEXT.json` records them without asserting a separate core
exported-term census. All three unsafe-mode summaries must remain empty.
Do not substitute an ordinary build or a recursive log prefix for the full
terminal kernel result.

## Decisions still requiring the source owner or maintainers

The concrete BS3 attribution and license grant are described in
`LICENSING-DECISION.md`. Maintainers must also agree on whether to accept
standalone packages, a `contrib/` development or a sequence of small upstream
contributions, and on supported toolchains and performance limits. No
maintainer contact, publication or upstream repository mutation is part of
the local package preparation performed here.

## References

- Pinned Cubical `CONTRIBUTING.md` and `NAMING.md`, retained in
  `release/upstream-reference/` with their hashes.
- [Cubical README](https://github.com/agda/cubical/blob/master/README.md)
  (retrieved 27 November 2026).
- [Coq-HoTT README](https://github.com/HoTT/Coq-HoTT),
  [style guide](https://github.com/HoTT/Coq-HoTT/blob/master/doc/STYLE.md)
  and [repository guidance](https://github.com/HoTT/Coq-HoTT/blob/master/AGENTS.md).
