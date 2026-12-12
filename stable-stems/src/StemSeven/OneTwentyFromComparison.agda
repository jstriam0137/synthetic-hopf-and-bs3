{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OneTwentyFromComparison where

-- A single choice of realizations with a sphere-to-Moore
-- comparison in degree 28 suffices. Existence is truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (isProp≤; ≤-refl)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
import StemSeven.HighFirstStage as First
import StemSeven.HighSecondStage as Second
import StemSeven.HighThirdStage as Third
import StemSeven.FourthDetection as Test
import StemSeven.HighSuspension as Susp
import StemSeven.SqEight as Sq
open import StemSeven.Projection using (Projection; SphereFibre; G)

open import StemSeven.Sixty using (span)
import StemSeven.LowerLifts as L

Input : Type₀
Input = PT.∥ Σ[ r ∈ First.Stage.R.RealizationData ]
  Σ[ s ∈ Second.At.Stage.R.RealizationData r ] Test.At.TestAt.Comparison r s (span r s) ∥₁

all-realizations : ((r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r)
  → Test.At.TestAt.Comparison r s (span r s)) → Input
all-realizations compare = PT.rec PT.squash₁
  (λ r → PT.map (λ s → r , s , compare r s) (Second.At.exists r)) First.exists

module Given (input : Input) where
  module FromSquare (h : Projection) (sq : Witness.Witness (cofib∙ (fst h)) 8 8 ≤-refl) where
    private
      module S = Iter.SphereMap 14 7 (fst h)
      module D = S.Square 8 8 ≤-refl sq
      f : S₊∙ 27 →∙ S₊∙ 20
      f = S.pointed 11
      top : Witness.Witness (cofib∙ (fst f)) 20 8 (12 , refl)
      top = subst (Witness.Witness (cofib∙ (fst f)) 20 8)
        (isProp≤ (D.bound 12) (12 , refl)) (D.persists 12)

    abstract
      at-twenty : ¬ (pos 120 ℤ[ π'Gr 26 (S₊∙ 20) ]· ST.∣ f ∣₂ ≡ 1π' 27)
      at-twenty killed = PT.rec isProp⊥ (λ { (r , s , compare) → PT.rec isProp⊥
        (λ d → Test.At.On.nonzero r s (span r s) d f top killed)
        (L.At.lower-lifts r s compare) }) input

      nonzero : ¬ (pos 120 ℤ[ G ]· ST.∣ suspMap 14 h ∣₂ ≡ 1π' 16)
      nonzero killed = at-twenty (Susp.On.annihilation-transfers h 11 (pos 120) killed)

  abstract
    one-twenty-nonzero : (h : Projection) → SphereFibre h →
      ¬ (pos 120 ℤ[ G ]· ST.∣ suspMap 14 h ∣₂ ≡ 1π' 16)
    one-twenty-nonzero h q = FromSquare.nonzero h (Sq.On.witness h q)
