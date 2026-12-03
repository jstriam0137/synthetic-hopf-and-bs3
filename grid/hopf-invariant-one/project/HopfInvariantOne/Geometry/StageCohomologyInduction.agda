{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StageCohomologyInduction where

-- A finite, degree-window induction for an actual pointed tower.  The
-- inputs are base surjectivity and exactness of the actual layer complex;
-- all later layer surjectivity and stage restriction-zero statements are
-- derived from the actual cofiber long exact sequence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Basic
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift

private
  variable
    ℓ : Level

module Window (X : ℕ → Pointed ℓ) (step : (s : ℕ) → X (suc s) →∙ X s)
  (G : AbGroup ℓ) (last : ℕ) (upper : ℕ → ℕ)
  (descending : (s : ℕ) → upper (suc s) ≤ upper s) where

  module Layer (s : ℕ) = PointedArrow (step s)
  module E (s d : ℕ) = Basic.Exact (step s) G d
  module D (s d : ℕ) = LC.Differential (step (suc s)) (step s) G d

  BaseSurjective : Type ℓ
  BaseSurjective = (d : ℕ) → d ≤ upper zero → isSurjective (E.quotient-pullback zero d)

  AugmentationExact : Type ℓ
  AugmentationExact = 1 ≤ last → (d : ℕ) → d ≤ upper 1
    → (z : coHomRed (suc d) G (Layer.Cofiber zero))
    → isInKer (E.quotient-pullback zero (suc d)) z → isInIm (D.differential zero d) z

  HigherExact : Type ℓ
  HigherExact = (s : ℕ) → suc (suc s) ≤ last → (d : ℕ) → d ≤ upper (suc (suc s))
    → (z : coHomRed (suc d) G (Layer.Cofiber (suc s)))
    → isInKer (D.differential s (suc d)) z → isInIm (D.differential (suc s) d) z

  module Consequences (base : BaseSurjective) (augmentation : AugmentationExact) (higher : HigherExact) where

    layers-surjective : (s : ℕ) → s ≤ last → (d : ℕ) → d ≤ upper s
      → isSurjective (E.quotient-pullback s d)
    layers-surjective zero within d degree-bound = base d degree-bound
    layers-surjective (suc zero) within d degree-bound =
      D.onto-from-augmentation-exact zero d (augmentation within d degree-bound)
        (base d (≤-trans degree-bound (descending zero)))
    layers-surjective (suc (suc s)) within d degree-bound =
      LC.Consecutive.onto-from-layer-exact (step (suc (suc s))) (step (suc s)) (step s) G d
        (higher s within d degree-bound)
        (layers-surjective (suc s) (≤-trans ≤-sucℕ within) d
          (≤-trans degree-bound (descending (suc s))))

    restrictions-zero : (s : ℕ) → s ≤ last → (d : ℕ) → d ≤ upper s
      → (x : coHomRed d G (X s)) → E.restriction s d .fst x ≡ 0ₕ∙ d
    restrictions-zero s within d degree-bound = E.surjective-quotient-zero-restriction s d
      (layers-surjective s within d degree-bound)

module ModTwo (X : ℕ → Pointed₀) (step : (s : ℕ) → X (suc s) →∙ X s)
  (last : ℕ) (upper : ℕ → ℕ)
  (descending : (s : ℕ) → upper (suc s) ≤ upper s) where
  module W = Window X step ℤ/2 last upper descending

  module Consequences (base : W.BaseSurjective) (augmentation : W.AugmentationExact)
    (higher : W.HigherExact) where
    module C = W.Consequences base augmentation higher

    module ComparisonStep {Y : Pointed₀} {L : EMCoordinates}
      (s : ℕ) (within : s ≤ last) (observations : Observations Y L) (u : X s →∙ Y)
      (degree-bound : (j : Fin (EMCoordinates.count L)) → EMCoordinates.degree L j ≤ upper s) where
      module Lifting = Lift.StageComparison (step s) observations u

      restrictions-zero : Lifting.RestrictionsZero
      restrictions-zero j v = C.restrictions-zero s within (EMCoordinates.degree L j) (degree-bound j) ST.∣ v ∣₂

      merely-comparison-step : PT.∥ Lifting.C.LiftData ∥₁
      merely-comparison-step = Lifting.merely-comparison-step restrictions-zero
