**Applied and accepted after fresh source validation.**

# Agda public naming and module placement

The table records the applied naming migration. The same terms and
normalization histories are retained.

| Current | Proposed | Reason |
|---|---|---|
| Spheres.Real.Real | Spheres.Real | Match the other three public sphere modules |
| Spheres.Real.NormalizedHopf | Homotopy.NormalizedHopf | The construction is generic in the pointed type and dimension |
| Tests.Spheres.Real.Client | Tests.Spheres.RealClient | Match the other individual contract clients |
| BaseNative | BaseEvaluationData | Coherent base evaluation input to coordinate transport |
| nativeBase | baseEvaluation | The supplied closed base evaluation |
| WithNative | WithEvaluationData | Parameterized lower-level construction |
| transportNative | transportEvaluationData | Transport of those coherent data |
| multiplicationReadback | normalizedMultiplicationFormula | Distinguish the normalized product formula from the raw factory formula |

These destinations were checked for collisions against all distributed Agda
sources. Private short mathematical binders are not renamed gratuitously.
