{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCorePasting where

-- The concrete accepted normalizer paths, with each intermediate square
-- named once in the small path-composition presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreDiagram as D
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as F
import SyntheticGeometry.BS3.Selected.CarrierNorthImageEquator as Q
import SyntheticGeometry.BS3.Selected.CarrierNorthFixedReaderImage as R
import SyntheticGeometry.BS3.Selected.CarrierNorthCalibration as Source
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreImageBeta as First
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreReaderBeta as Second
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B)
  (d : F.Reading.ImageData input A B e k)
  (c : Q.Reading.Calibration input A B e k d) where
  module SourcePanel = Source.Source.P input using (leg)

  data′ : P.Pasting
  data′ .P.Pasting.Source = Square.Oriented (SourcePanel.leg S.north)
    (SourcePanel.leg S.south) (SourcePanel.leg S.north) (SourcePanel.leg S.south)
  data′ .P.Pasting.Target = Canonical.SquareAt {A = A} S.north
  data′ .P.Pasting.source-start = Source.Source.circle-image input i0
  data′ .P.Pasting.source-end = Source.Source.circle-image input i1
  data′ .P.Pasting.raw-end = F.Reading.ImageData.cell d i0
  data′ .P.Pasting.composite-end = D.Reading.At.Diagram.new input A B e k d c i1
  data′ .P.Pasting.final-end = F.Reading.ImageData.cell d i1
  data′ .P.Pasting.send = D.Reading.At.Diagram.g₁ input A B e k d c
  data′ .P.Pasting.first = D.Reading.At.Diagram.first-image input A B e k d c
  data′ .P.Pasting.first′ = Source.Source.circle-image input
  data′ .P.Pasting.second = D.Reading.At.Diagram.second-image input A B e k d c
  data′ .P.Pasting.second′ = R.Reading.image input A B e k d c
  data′ .P.Pasting.sequential = D.Reading.At.Diagram.new input A B e k d c
  data′ .P.Pasting.direct = D.Reading.At.Diagram.direct-image input A B e k d c
  data′ .P.Pasting.tail = F.Reading.ImageData.cell d
  data′ .P.Pasting.first-beta = First.Reading.At.beta input A B e k d c
  data′ .P.Pasting.second-beta = Second.Reading.At.beta input A B e k d c
  data′ .P.Pasting.composition = D.Reading.At.Diagram.composition input A B e k d c

  composition : P.Result data′
  composition = P.read data′
