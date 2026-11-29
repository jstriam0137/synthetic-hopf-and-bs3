{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthCoreImageBeta where

-- Use the concrete diagram as a term, avoiding another instantiation
-- of its complete higher proof module merely to read one chosen path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreDiagram as Data
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthImageEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierSouthNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierSouthSource as South

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module F = Frame.Reading input A B e k using (ImageData)
  module Q = Equator.Reading input A B e k using (Calibration)
  module Source = Pole.Source input using (exact)
  module Src = South.Source input using (circle-to-section)
  module At (d : F.ImageData) (c : Q.Calibration d) where
    beta : Data.Reading.At.Diagram.first-image input A B e k d c ≡ Src.circle-to-section
    beta = Source.exact
