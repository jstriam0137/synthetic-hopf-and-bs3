{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCoreReaderBeta where

-- Use the concrete diagram as a term, avoiding another instantiation
-- of its complete higher proof module merely to read one chosen path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreDiagram as Data
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierNorthImageEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierNorthFixedReaderImage as Reader

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module F = Frame.Reading input A B e k using (ImageData)
  module Q = Equator.Reading input A B e k using (Calibration)
  module R = Reader.Reading input A B e k using (image)
  module At (d : F.ImageData) (c : Q.Calibration d) where
    beta : Data.Reading.At.Diagram.second-image input A B e k d c ≡ R.image d c
    beta = refl
