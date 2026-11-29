{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=48 #-}
module SyntheticGeometry.BS3.Selected.PoleCompatibilityFaceNorth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreAdjustedData as Core
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneAdjustedData as Plane
import SyntheticGeometry.BS3.Selected.CarrierEndpointSolutions as Solutions
import SyntheticGeometry.BS3.Selected.CarrierTargetEndpointCorrections as Corrections
import SyntheticGeometry.BS3.Selected.PoleCompatibilityCalibration as Correct
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module F = Core.Reading.F input A B e k using (ImageData)
  module Q = Core.Reading.Q input A B e k using (Calibration)
  private
    module C = Correct.Reading input A B e k
    module S = Solutions.Reading input A B e k
    module H = Corrections.Reading input A B e k
    module P = Plane.Reading.Image input A B e k using (face)

  module At (d : F.ImageData) (c : Q.Calibration d) where
    private
      module A₁ = Core.Reading.At.Image input A B e k d c using (face)
    
    top : cong (cong (λ f → f T.top)) A₁.face ∙ H.north-top
      ≡ cong (cong (λ f → f T.top)) P.face
    top = C.north-top
    

    bottom : cong (cong (λ f → f T.bottom)) A₁.face ∙ H.north-bottom
      ≡ cong (cong (λ f → f T.bottom)) P.face
    bottom = C.north-bottom
