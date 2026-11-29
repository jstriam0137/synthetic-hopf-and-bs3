{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthCorePasting where

-- The concrete accepted normalizer paths, with each intermediate square
-- named once in the small path-composition presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreDiagram as D
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as F
import SyntheticGeometry.BS3.Selected.CarrierSouthImageEquator as Q
import SyntheticGeometry.BS3.Selected.CarrierSouthFixedReaderImage as R
import SyntheticGeometry.BS3.Selected.CarrierSouthSource as Source
import SyntheticGeometry.BS3.Selected.CarrierSouthNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreImageBeta as First
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreReaderBeta as Second
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P
import SyntheticGeometry.BS3.Selected.PathImageDiagramBuild as Build

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B)
  (d : F.Reading.ImageData input A B e k)
  (c : Q.Reading.Calibration input A B e k d) where
  original : P.Pasting
  original = Build.build
    (D.Reading.At.Diagram.g₁ input A B e k d c)
    (D.Reading.At.Diagram.first-image input A B e k d c)
    (D.Reading.At.Diagram.second-image input A B e k d c)
    (D.Reading.At.Diagram.new input A B e k d c)
    (D.Reading.At.Diagram.direct-image input A B e k d c)
    (F.Reading.ImageData.cell d)
    (D.Reading.At.Diagram.composition input A B e k d c)

  data′ : P.Pasting
  data′ = Build.rebind original (Source.Source.circle-to-section input)
    (R.Reading.image input A B e k d c)
    (First.Reading.At.beta input A B e k d c)
    (Second.Reading.At.beta input A B e k d c)

  composition : P.Result data′
  composition = P.read data′
