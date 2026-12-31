{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventhMooreGaps where

-- The seven-incidence pair in the circle filtration contributes
-- nothing in degrees 17 through 20.
open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.Group.Base using (π')
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
import StableStems.SixthRange as Sixth
open import StableStems.SeventhRange using (seventh-stem)
import MooreCyclic
import MooreGap

module Seven = MooreCyclic.Model 11 7
private
  module A = MooreGap.At 11 7 14 (8 , refl) (7 , refl) (8 , refl) (7 , refl) using (gap)
  module B = MooreGap.At 11 7 15 (7 , refl) (6 , refl) (7 , refl) (6 , refl) using (gap)
  module C = MooreGap.At 11 7 16 (6 , refl) (5 , refl) (6 , refl) (5 , refl) using (gap)
  module D = MooreGap.At 11 7 17 (5 , refl) (4 , refl) (5 , refl) (4 , refl) using (gap)

abstract
  seventeen : isContr (π' 17 Seven.Y)
  seventeen = A.gap 24 1 (inverse 7 24 5 17 refl) (inverse 1 7 1 6 refl)
    (Chart.period 23 _ (third-stem 8)) (λ _ → isContr→isProp (fourth-stem 7) _ _)

  eighteen : isContr (π' 18 Seven.Y)
  eighteen = B.gap 1 1 (inverse 7 1 1 0 refl) (inverse 1 7 1 6 refl)
    (λ _ → isContr→isProp (fourth-stem 7) _ _) (λ _ → isContr→isProp (fifth-stem 6) _ _)

  nineteen : isContr (π' 19 Seven.Y)
  nineteen = C.gap 1 2 (inverse 7 1 1 0 refl) (inverse 2 7 1 3 refl)
    (λ _ → isContr→isProp (fifth-stem 6) _ _) (Sixth.At.exponent-two 5)

  twenty : isContr (π' 20 Seven.Y)
  twenty = D.gap 2 240 (inverse 7 2 4 1 refl) (inverse 240 7 103 3 refl)
    (Sixth.At.exponent-two 5) (Chart.period 239 _ (seventh-stem 4))
