{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCommonCapRoute where

-- The actual complete-cap image follows the same common circle prefix;
-- its remaining plane/read2 path retains the prescribed final unit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCapRoute as Original
import SyntheticGeometry.BS3.Selected.CarrierNorthFixedCapRoute as Fixed
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreCommon as Core
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneCommon as Plane
import SyntheticGeometry.BS3.Selected.CarrierNorthCalibration as Source
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreDiagram as Diagram

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Original.Reading input A B e k using (start; finish; route)

  source : R.start ≡ Fixed.Reading.core input A B e k i0
  source = sym (cong (Diagram.Reading.send input A B e k)
    (Source.Source.circle-image input))
  core = Core.Reading.core input A B e k
  prefix : R.start ≡ Core.Reading.common input A B e k
  prefix = source ∙ core
  direct : Core.Reading.common input A B e k ≡ R.finish
  direct = Plane.Reading.direct input A B e k
  comparison : R.route ≡ prefix ∙ direct
  comparison = Fixed.Reading.comparison input A B e k
    ∙ cong (λ p → source ∙ core ∙ p) (Plane.Reading.comparison input A B e k)
    ∙ assoc source core direct
