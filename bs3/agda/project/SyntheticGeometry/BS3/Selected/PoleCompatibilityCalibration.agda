{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=32 #-}
module SyntheticGeometry.BS3.Selected.PoleCompatibilityCalibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathr-cancel)
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierTargetEndpointCorrections as Corrections
import SyntheticGeometry.BS3.Selected.CarrierEndpointSolutions as Solutions

-- The fixed plane face and the loop at its target determine the adjusted
-- calibration by the original solver equivalence. The same calibration
-- works at any other pole with the same target loop.
module Correct {ℓ ℓ′} {X : Type ℓ} {v w : X} {D : Type ℓ′}
  (assemble : D → v ≡ w) (solve : v ≡ w → D)
  (section : (f : v ≡ w) → assemble (solve f) ≡ f)
  (fixed : v ≡ w) (h : w ≡ w) where

  calibration : D
  calibration = solve (fixed ∙ sym h)

  law : assemble calibration ∙ h ≡ fixed
  law = cong (_∙ h) (section (fixed ∙ sym h)) ∙ compPathr-cancel h fixed

  reuse : (h′ : w ≡ w) → h ≡ h′ → assemble calibration ∙ h′ ≡ fixed
  reuse h′ p = cong (assemble calibration ∙_) (sym p) ∙ law

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private
    module H = Corrections.Reading input A B e k
    module C = Solutions.Reading input A B e k
    module N = Correct C.North.assemble C.North.solve C.North.solve-law C.north-face H.north-top
    module S = Correct C.South.assemble C.South.solve C.South.solve-law C.south-face H.north-bottom

  north = N.calibration
  south = S.calibration

  north-top : C.North.assemble north ∙ H.north-top ≡ C.north-face
  north-top = N.law
  north-bottom : C.South.assemble south ∙ H.north-bottom ≡ C.south-face
  north-bottom = S.law

  south-top : H.north-top ≡ H.south-top → C.North.assemble north ∙ H.south-top ≡ C.north-face
  south-top = N.reuse H.south-top
  south-bottom : H.north-bottom ≡ H.south-bottom → C.South.assemble south ∙ H.south-bottom ≡ C.south-face
  south-bottom = S.reuse H.south-bottom
