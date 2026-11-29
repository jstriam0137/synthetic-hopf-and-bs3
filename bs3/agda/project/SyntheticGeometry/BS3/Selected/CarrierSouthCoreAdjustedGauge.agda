{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthCoreAdjustedGauge where

-- The adjustment is the original four-edge common gauge, term for term.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthImageEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreCommon as Route
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreAdjustedData as Data

gauge : (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B)
  (d : Frame.Reading.ImageData input A B e k)
  (c : Equator.Reading.Calibration input A B e k d)
  → Data.Reading.At.Image.adjustment input A B e k d c
    ≡ Route.Reading.gauge input A B e k
gauge input A B e k d c = refl
