{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ThirdJamesCorrection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import RelativeMixedCup as Cup
import RelativeMixedDegree as Pair
import RelativeMeasuredCorrection as Measure
import UndoubledThirdJamesLift as Lift
import ThirdMixedCubicEvaluation as Eval
import ThirdMixedDegreeThree as Three

-- The relative class and mixed functional are both geometric choices under
-- propositional truncation. Only their measured absolute value is required.
calibrated-correction : Eval.QuadraticCalibration → (v : fst Measure.G) → Measure.Correction v
calibrated-correction cal v = PT.rec2 PT.squash₁ choose Lift.pointed-attaching-lift Cup.relative-mixed-map
  where
  choose : Lift.PointedLift → (Σ[ h ∈ Cup.Trivialization ] Cup.Extension h) → Measure.Correction v
  choose (f , over , null) (h , ext) =
    Measure.Measured.correct ST.∣ f ∣₂ (cong ST.∣_∣₂ null) (Pair.pairing (fst ext))
      (Three.calibrated-degree-three cal f (λ s → cong (λ a → fst a s) over) h ext) v
