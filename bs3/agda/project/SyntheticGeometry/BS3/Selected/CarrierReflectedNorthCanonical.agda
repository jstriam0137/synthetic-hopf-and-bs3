{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedNorthCanonical where

-- The full chosen equator proof, with only its geometry subexpression
-- replaced by the exact source/Pair/unit normal form. The read2, edge,
-- source-tail and native end-tail operations remain literal.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierReflectedNorthEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleBindingData as Data
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleCanonical as Canonical
import SyntheticGeometry.BS3.Selected.CarrierReflectedGeometry as Geometry
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module E = Equator.Reading input B e k using (outgoing; normalized; reading)
  module R = Equator.Reading.R input B e k using (reflected)
  module F = Equator.Reading.F input B e k using (ImageData; module ImageData; complete)
  module P = Panel.Motion input using (reflected-mark)
  module Q = Geometry.Motion.At input B k S.north using (source)
  module G = Data.Reading.At.G input B e k true using (equatorial)
  module C = Data.Reading.At.C input B e k true using (canonical)
  module A = Data.Reading.At.C.At input B e k true
    (P.reflected-mark S.north) Q.source G.equatorial C.canonical
    using (image-with; image-exact)
  module N = Canonical.Motion.At input B k true
    (P.reflected-mark S.north) Q.source using (normalize; module C)

  normalized = A.image-with N.C.simple
  geometry : E.normalized ≡ normalized
  geometry = sym A.image-exact ∙ cong A.image-with N.normalize

  reading : R.reflected S.north ∙ cong F.ImageData.incoming F.complete
    ≡ E.outgoing ∙ normalized
  reading = E.reading ∙ cong (E.outgoing ∙_) geometry
