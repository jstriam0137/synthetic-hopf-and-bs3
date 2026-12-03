{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorBigradedGenerators where

-- Every h_j is nonzero in its exact internal-degree 2^j component of
-- actual normalized polynomial cohomology. This does not assert that
-- it spans the component or identify this cohomology with Steenrod Ext.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MilnorProjection as Projection
import HopfInvariantOne.Algebra.MilnorCoassociativity as Coassoc
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorGenerators as Generators
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.MilnorBigraded as Bigraded

module I = Internal.At 1

power : (j : ℕ) → I.G.Homogeneous (Projection.twoPower j) .fst
power j = I.G.cast (Nat.·-identityʳ (Projection.twoPower j)) (I.xiPower Fin.zero 1 j)

power-agrees : (j : ℕ) → power j .fst ≡ Generators.h j
power-agrees j = I.xiPower-underlying Fin.zero 1 j
  ∙ Coassoc.Powers.power-as-frobenius (Full.C 1) j (I.Slots.ξ Fin.zero 1)

h : (j : ℕ) → Bigraded.N (Projection.twoPower j) 1 .fst
h j = Generators.normalized-h j ,
  (cong (I.G.Level.discard (Projection.twoPower j) .fst) (sym (power-agrees j)) ∙ power j .snd)

h-closed : (j : ℕ)
  → Bigraded.d (Projection.twoPower j) 1 .fst (h j)
    ≡ AbGroupStr.0g (Bigraded.N (Projection.twoPower j) 2 .snd)
h-closed j = kerGroup≡ (Bigraded.discard (Projection.twoPower j) 2) (Generators.normalized-h-closed j)

module H (j : ℕ) = Bigraded.Cohomology (Projection.twoPower j) 0

cycle : (j : ℕ) → H.Cycles j .fst
cycle j = h j , h-closed j

class : (j : ℕ) → Bigraded.CohomologyPositive (Projection.twoPower j) 0 .fst
class j = H.class j (cycle j)

class-nonzero : (j : ℕ) → class j ≡ H.Hg.0g j → ⊥
class-nonzero j equal = PT.rec isProp⊥
  (λ { (p , boundary) → Generators.h-nonzero j
    (sym (cong (λ z → z .fst .fst .fst) boundary) ∙ Generators.d₀-zero (p .fst .fst)) })
  (H.class-zero→image j (cycle j) equal)
