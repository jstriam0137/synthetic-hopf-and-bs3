{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierPlaneOutgoingFaceData where

-- The prescribed plane/read2 outgoing face in scalar form. This data
-- depends only on fixed circle/native marks, not a carrier common gauge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as Pole
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Common
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor
import SyntheticGeometry.BS3.Selected.ScalarCommonPasting as Scalar

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (b : Bool) where
  module N = Pole.Global input B using (leg-mark; outgoing-gauge; module P)
  module Plane = N.P using (plane)
  module L = U.Longitude A B e using (read2; edge)
  module Target = Common.Common input A B e using (reads; leg)

  edge = L.edge (J.inl b)
  target = refl ∙ edge
  gauge : cong (cong L.read2) (N.leg-mark b) ∙ edge ≡ Target.reads b
  gauge = sym (Functor.with-tail Plane.plane L.read2
    (J.push true b) (sym (J.push false b)) (sym (rUnit (Target.leg b))))

  module D = Scalar.Diagram (cong L.read2) refl refl
    (N.leg-mark b) (N.leg-mark b) edge target (Target.reads b) gauge
    using (Source; Reader; Face; assemble)
  source : D.Source
  source = N.outgoing-gauge b
  reader : D.Reader
  reader = refl ∙ lUnit target
  original : D.Face
  original = D.assemble source reader
