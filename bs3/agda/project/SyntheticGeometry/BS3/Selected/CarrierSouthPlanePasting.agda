{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthPlanePasting where

-- The exact native plane/read2 normalizer diagram with named intermediate
-- squares. Its final unit adjustment remains the prescribed native term.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram as D
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as PoleImage
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneImageBeta as First
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneReaderBeta as Second
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P
import SyntheticGeometry.BS3.Selected.PathImageDiagramCancellation as Cancel

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) where
  module N = Native.Reading input A B e using (native-south; south-adjust)
  module Pole = PoleImage.Global input B using (image)

  data′ : P.Pasting
  data′ .P.Pasting.Source = Square.Oriented (U.arc (J.inl true)) (U.arc (J.inl false))
    (U.arc (J.inl false)) (U.arc {A = J.join Bool B} (J.inl true))
  data′ .P.Pasting.Target = Canonical.SquareAt {A = A} S.south
  data′ .P.Pasting.source-start = Pole.image false i0
  data′ .P.Pasting.source-end = Pole.image false i1
  data′ .P.Pasting.raw-end = D.Reading.Reader.sequential input A B e i1
  data′ .P.Pasting.composite-end = D.Reading.Diagram.new input A B e i1
  data′ .P.Pasting.final-end = N.native-south
  data′ .P.Pasting.send = D.Reading.Diagram.g₁ input A B e
  data′ .P.Pasting.first = D.Reading.Diagram.first-image input A B e
  data′ .P.Pasting.first′ = Pole.image false
  data′ .P.Pasting.second = D.Reading.Diagram.second-image input A B e
  data′ .P.Pasting.second′ = D.Reading.Reader.sequential input A B e
  data′ .P.Pasting.sequential = D.Reading.Diagram.new input A B e
  data′ .P.Pasting.direct = D.Reading.Diagram.direct-image input A B e
  data′ .P.Pasting.tail = sym (D.Reading.Reader.sequential input A B e) ∙ N.south-adjust
  data′ .P.Pasting.first-beta = First.Reading.beta input A B e
  data′ .P.Pasting.second-beta = Second.Reading.beta input A B e
  data′ .P.Pasting.composition = D.Reading.Diagram.composition input A B e

  composition : Cancel.Result data′ N.south-adjust
  composition = Cancel.read data′ N.south-adjust
