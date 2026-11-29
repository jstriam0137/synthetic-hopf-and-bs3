{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouthCoreAdjustedBeta where

-- Isolate the judgmental binding of the original common route to the
-- source of the adjusted-image equation before composing that equation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthImageEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreCommon as Route
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreAdjustedData as Data
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreAdjustedGauge as Gauge
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreDiagram as Diagram

source : (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B)
  (d : Frame.Reading.ImageData input A B e k)
  (c : Equator.Reading.Calibration input A B e k d)
  → Route.Reading.At.direct input A B e k d c
    ≡ Data.Reading.At.Image.original input A B e k d c
source input A B e k d c = sym (cong
  (λ p → sym p ∙ Diagram.Reading.At.Diagram.direct-image input A B e k d c
    ∙ Frame.Reading.ImageData.cell d)
  (Gauge.gauge input A B e k d c))
