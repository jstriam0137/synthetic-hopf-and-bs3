{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierCapCalibration where

-- The remaining higher obligations are equalities of the actual square
-- comparison paths with projections of the complete cap-data comparison.
-- They are not endpoint equalities and are not asserted by this criterion.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.CarrierProfileCriterion as Criterion
import SyntheticGeometry.BS3.Selected.NormalizePoleCaps as Caps
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as BR
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual

NorthCalibration : Type₀
NorthCalibration = (k : Real)
  → Criterion.Concrete.cell-image k S.north ≡ Caps.Reading.image-north k

SouthCalibration : Type₀
SouthCalibration = (k : Real)
  → Criterion.Concrete.cell-image k S.south ≡ Caps.Reading.image-south k

module Calibrated (north : NorthCalibration) (south : SouthCalibration) where
  north-cap : (k : Real)
    → Criterion.Concrete.Complete.cap-north k ≡ Caps.Selected.north-cap
  north-cap k = cong (λ p → sym p ∙ Caps.Reading.source k .snd .fst) (north k)
    ∙ Caps.Reading.cap-north k

  south-cap : (k : Real)
    → Criterion.Concrete.Complete.cap-south k ≡ Caps.Selected.south-cap
  south-cap k = cong (λ p → sym p ∙ Caps.Reading.source k .snd .snd) (south k)
    ∙ Caps.Reading.cap-south k

  north-matching : Criterion.Concrete.NorthMatching
  north-matching k = north-cap k ∙ sym (north-cap S.north)

  south-matching : Criterion.Concrete.SouthMatching
  south-matching k = south-cap k ∙ sym (south-cap S.north)

  profile : BR.marked ≡ Actual.actual-longitude
  profile = Criterion.Concrete.profile-from-caps north-matching south-matching
