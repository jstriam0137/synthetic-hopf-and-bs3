{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthTargetComparison where

-- The complete original core and plane ending readers are compared
-- through the shared circle/core/chart datum. Its entire first-coordinate
-- path is authoritative for the remaining marked-face calibration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreTargetBinding as Core
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneTargetBinding as Plane
import SyntheticGeometry.BS3.Selected.CarrierNorthTargetReadingData as Target
import SyntheticGeometry.BS3.Selected.DependentReadingDataPath as Path

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Core.Reading input A B e k using (actual; comparison)
  module P = Plane.Reading input A B e k using (actual; comparison)
  module S = Target.Reading input A B e k using (Fill; source; finish; comparison)
  module D = Target.Reading.D input A B e k using (Data)

  core : D.Data S.source S.finish
  core = C.actual
  plane : D.Data S.source S.finish
  plane = P.actual
  comparison : core ≡ plane
  comparison = C.comparison ∙ sym S.comparison ∙ sym P.comparison
  projection : fst core ≡ fst plane
  projection = cong fst comparison
  readback : snd core ≡ cong (λ p → subst S.Fill p (snd S.source)) projection ∙ snd plane
  readback = Path.Family.readback S.Fill comparison
