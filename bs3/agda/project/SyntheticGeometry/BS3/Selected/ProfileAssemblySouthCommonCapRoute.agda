{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouthCommonCapRoute where

-- The actual complete-cap image follows the same common circle prefix;
-- its remaining plane/read2 path retains the prescribed final unit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCapRoute as Original
import SyntheticGeometry.BS3.Selected.CarrierSouthFixedCapRoute as Fixed
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreCommon as Core
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneCommon as Plane
import SyntheticGeometry.BS3.Selected.CarrierSouthSource as Source
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreDiagram as Diagram

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Original.Reading input A B e k using (start; finish; route)

  source : R.start ≡ Fixed.Reading.core input A B e k i0
  source = sym (cong (Diagram.Reading.send input A B e k)
    (Source.Source.circle-to-section input))
  core = Core.Reading.core input A B e k
  prefix : R.start ≡ Core.Reading.common input A B e k
  prefix = source ∙ core
  direct : Core.Reading.common input A B e k ≡ R.finish
  direct = Plane.Reading.direct input A B e k
  comparison : R.route ≡ prefix ∙ direct
  comparison = Fixed.Reading.comparison input A B e k
    ∙ cong (λ p → source ∙ core ∙ p) (Plane.Reading.comparison input A B e k)
    ∙ assoc source core direct
