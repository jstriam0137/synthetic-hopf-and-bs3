{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedSouthMappedFace where

-- The full chosen pole binding with its mapped source/Pair face and
-- the literal prescribed native edge change.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierReflectedSouthCanonical as Original
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleMappedFace as Tail
import SyntheticGeometry.BS3.Selected.CarrierReflectedGeometry as Geometry
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module O = Original.Reading input B e k using (normalized)
  module P = Panel.Motion input using (reflected-mark)
  module Q = Geometry.Motion.At input B k S.south using (source)
  module C = Tail.Motion.At.Calculation input B e k false
    (P.reflected-mark S.south) Q.source using (simple; normalize)

  normalized = C.simple
  comparison : O.normalized ≡ normalized
  comparison = C.normalize
