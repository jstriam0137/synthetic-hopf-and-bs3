{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCoreRawData where

-- Calibration-independent original raw data. These are the literal
-- source/map/identity-reader terms shared by the full diagram and the
-- target-reader comparison, without importing endpoint proof choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private
    module Source = Pole.SourceNorth input using (core)
    module P = Pole.SourceNorth.Src.P input using (raw)
    module D = Pole.SourceNorth.Src.D input using (circle-column)
    module I = Pole.SourceNorth.Image input using (source; target; before)
    module M = Image.Reading input A B e k using (f)

  circle-raw : T.Fill (I.source i0)
  circle-raw = Longitude.read (D.circle-column true) true false
  carrier-raw : T.Fill (I.target i0)
  carrier-raw = P.raw S.north
  first-reading : T.read Source.core I.before circle-raw ≡ carrier-raw
  first-reading = fromPathP (Longitude.read-map Source.core (D.circle-column true) true false)

  before : T.map (M.f ∘ Source.core) (I.source i0) ≡ T.map M.f (I.target i0)
  before = T.chain Source.core M.f I.before refl
  raw : T.Fill (T.map M.f (I.target i0))
  raw = Square.map-square M.f carrier-raw
  reading : T.read (M.f ∘ Source.core) before circle-raw ≡ raw
  reading = sym (T.sequential Source.core M.f
      {x = I.source i0} {y = I.target i0} {w = T.map M.f (I.target i0)}
      I.before refl circle-raw)
    ∙ cong (T.read M.f {u = I.target i0} {v = T.map M.f (I.target i0)} refl)
      first-reading ∙ transportRefl raw
