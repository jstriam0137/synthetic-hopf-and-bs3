# Optimization scope and next candidates

The mathematical endpoints were already checked before this migration. The
present changes preserve the general machinery and its computational behavior.
No record eta rule, proof opacity, matching path or universe constraint was
altered to obtain a smaller program.

Implemented changes:

- Removed 209 repeated internal Rocq `Print Assumptions` commands. The external
  contract reports, source audit, source-closure audit and recursive kernel check
  are still required. This reduces diagnostic work and log volume, without
  changing proof terms.
- Reorganized modules into subject directories and rewrote imports. This is an
  interface/readability change; no runtime gain is assumed.
- Mapped historical Rocq scheduling costs to the new module paths. Each recorded
  measurement remains tied to the schedule in its preserved native input snapshot;
  updating distribution metadata does not change an earlier measurement.
- Removed absent Agda scheduling anchors and copied historical logs from the
  distribution metadata. The scheduler already ignored absent anchors, so this
  does not change its partition. Original logs remain in the frozen archives.
- Added a standard Dune development build beside the audited acceptance driver.
  Its timing does not include the driver's recursive and assumption audits.

`docs/environment.json`, the receipts and `BUILD_BINDING.json` identify the
measurement scopes. Several builds overlap on the laptop, so comparing their
wall times with an isolated baseline would not establish a causal speedup.
The archive includes the unchanged source-only baseline evidence for comparison.

The main remaining proof-engineering targets are the high source-comparison
stages in Rocq and the high normalized-evaluation stages in Agda. A useful next
experiment should isolate one repeatedly elaborated subterm or conversion,
prove a reusable interface for it, test the lower-dimensional controls, and
then recheck the same octonionic endpoint. It should preserve full matching and
constant-section histories. Replacing those histories by value-only equalities
would change the theorem required by the assembly and is not an optimization.

No new mathematical route is needed merely to shorten names or split modules.
The remaining style tasks are listed separately in `STYLE_REVIEW.md`; they
should not be confused with unproved mathematical obligations.
