# Which spheres are H-spaces?

In safe Cubical Agda, a coherent H-space structure on the library sphere $S^n$ implies $n\in\{0,1,3,7\}$. This is the H-space formulation of the Hopf-invariant-one theorem. The four examples are available in the published grid construction. The proof here uses its seven-sphere multiplication. [Mathematical guide](MATHEMATICS.md) · [Four positive cases](https://github.com/jstriam0137/synthetic-hopf-and-bs3/releases/tag/v0.1.0)

## Use the theorem

| Declaration | What a caller gets |
| --- | --- |
| [`classification`](project/HopfInvariantOne/Continuation/SphericalHopfInvariantOne.agda) | A propositionally truncated disjunction of dimension equalities, given a natural number and an H-space on its pointed sphere. |
| [`sphere-dimension`](client/SphericalDimensionClient.agda) | The actual four-way disjunction, obtained by decidable equality of natural numbers. |

```agda
sphere-dimension : (n : ℕ) → HSpace (S₊∙ n) → Listed n
```

The client uses the standard sphere and H-space record. The unit is the distinguished point of the sphere. The record supplies multiplication, the two unit homotopies and their agreement at that point. [H-space record](cubical/Cubical/Homotopy/HSpace.agda) · [Disjunction and readback](project/HopfInvariantOne/Continuation/SphericalDimensionReadback.agda)

## Reproduce the check

Use the [optimization checker](../../OPTIMIZATION.md) for this checkout, including the [shared Hopf package](../shared/README.md). The commands below reproduce the original release from its archived directory and intentionally check its frozen source hashes.

Run `python3 -B verify_release.py` to verify the shipped sources, receipts and dependency graphs using Python alone.

Set `AGDA_RUNTIME` to the directory containing the pinned Linux `agda` executable and its configured `data/` directory. From this supplement directory, use Python 3.12 on Linux or WSL2. [Toolchain setup](TOOLCHAIN.md)

```sh
python3 -B replay_classification.py --run --runtime "$AGDA_RUNTIME"
```

The command creates a fresh work directory, prints its location, and runs the 33-stage plan with one compiler process and a 22,016 MiB GHC heap cap. Use `--staged-runs /path/to/parent` to choose where to keep its outputs. Omit `--run` for the source, compiler, static closure and stage-plan preflight. Exit 0 on a full build means all checks passed within 7,200 seconds. Exit 2 with `status: verified` records a successful classification and validation over that time limit. Other failures are reported separately.

## Clean laptop result

**Verified in 13,285.241 seconds (3 h 41 min 25 s). The two-hour target was missed by 1 h 41 min 25 s.** The final endpoint and independent external client both passed. The compiler reported 3,119 modules in the endpoint closure and 3,121 in the client closure. The foundations audit recorded zero unresolved source-review entries. [Clean receipt](evidence/clean/receipt.json) · [Measurements and provenance](evidence/README.md) · [Foundations](FOUNDATIONS.md)

The ZIP supplies every checked project, library and client source, plus reference copies of the 21 imported compiler primitive modules. The build obtains its builtin runtime from the independently pinned compiler installation. `evidence/clean/sources.json` inventories the **original staged pool**, including unused checkpoint files. The [verified client manifest](evidence/clean/verified-foundations.json) identifies the files shipped for this theorem. The proof, client, library flags and compiler stages match the recorded run. The standalone driver stages them from this directory. [License](LICENSE) · [Attribution and provenance](NOTICE.md)
