{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCoreAdjustedImage where

-- Exact readback from the already checked common route to its complete
-- adjusted image data, without copying the concrete diagram scope.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierNorthImageEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreCommon as Route
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreAdjustedData as Data
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreAdjustedBeta as Beta

exact : (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B)
  (d : Frame.Reading.ImageData input A B e k)
  (c : Equator.Reading.Calibration input A B e k d)
  → Route.Reading.At.direct input A B e k d c
    ≡ Data.Reading.At.Image.image input A B e k d c
exact input A B e k d c = Beta.source input A B e k d c
  ∙ Data.Reading.At.Image.comparison input A B e k d c
