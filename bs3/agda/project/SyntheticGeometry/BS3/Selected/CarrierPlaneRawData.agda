{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierPlaneRawData where

-- The exact native plane raw reading, uniformly at both poles. This
-- data precedes every derived common-gauge and endpoint calibration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (b : Bool) where
  private
    module I = Pole.Native.Image input B b using (source; target; before)
    module Plane = Native.Reading.P.P input A B e using (plane; shared)
    module D = Native.Reading.P.D input A B e using (circle-column)
    module L = Native.Reading.L input A B e using (read2)

  circle-raw : T.Fill (I.source i0)
  circle-raw = Longitude.read (D.circle-column b) true false
  plane-raw : T.Fill (I.target i0)
  plane-raw = Longitude.read (Plane.shared b) true false
  first-reading : T.read Plane.plane I.before circle-raw ≡ plane-raw
  first-reading = fromPathP (Longitude.read-map Plane.plane (D.circle-column b) true false)
  before : T.map (L.read2 ∘ Plane.plane) (I.source i0) ≡ T.map L.read2 (I.target i0)
  before = T.chain Plane.plane L.read2 I.before refl
  raw : T.Fill (T.map L.read2 (I.target i0))
  raw = Square.map-square L.read2 plane-raw
  reading : T.read (L.read2 ∘ Plane.plane) before circle-raw ≡ raw
  reading = sym (T.sequential Plane.plane L.read2
      {x = I.source i0} {y = I.target i0} {w = T.map L.read2 (I.target i0)}
      I.before refl circle-raw)
    ∙ cong (T.read L.read2 {u = I.target i0} {v = T.map L.read2 (I.target i0)} refl)
      first-reading ∙ transportRefl raw
