{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthPlaneImageBeta where

-- Exact beta of one concrete plane/read2 composition field, obtained
-- directly from the already checked normalizer witness.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram as Data
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as Pole
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Normalizer

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) where
  module P = Pole.Global input B using (image)
  module N = Normalizer.Native input B false using (exact)
  beta : Data.Reading.Diagram.first-image input A B e ≡ P.image false
  beta = N.exact
