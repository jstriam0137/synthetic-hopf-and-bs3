{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthCoreDiagram where

-- Compose the exact circle-to-core normalizer with the actual south
-- reader. The complete first raw reading, identity second raw reading,
-- all four marked faces, and final equatorial cell remain explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthFixedReaderImage as Reader
import SyntheticGeometry.BS3.Selected.CarrierSouthNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.SquareRebaseImageComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Reader.Reading input A B e k
    using (after; face; image; reader)
  module Base = Reader.Reading.R input A B e k using (target; raw; source-fixed)
  module M = Reader.Reading.M input A B e k using (f)
  module F = Reader.Reading.F input A B e k using (raw; ImageData; module ImageData)
  module Q = Reader.Reading.Q input A B e k using (Calibration)
  module L = Reader.Reading.L input A B e k using (start; finish)
  module Source = Pole.Source input using (core; exact)
  module Src = Pole.Source.Src input using (circle-to-section)
  module P = Pole.Source.Src.P input using (raw)
  module D = Pole.Source.Src.D input using (circle-column)
  module I = Pole.Source.Image input using (source; target; before; after; face; calculation)

  circle-raw : T.Fill (I.source i0)
  circle-raw = Longitude.read (D.circle-column false) true false
  carrier-raw : T.Fill (I.target i0)
  carrier-raw = P.raw S.south
  first-reading : T.read Source.core I.before circle-raw ≡ carrier-raw
  first-reading = fromPathP
    (Longitude.read-map Source.core (D.circle-column false) true false)

  send : T.Fill (I.target i1) → T.Fill (R.after i1)
  send = T.read M.f R.after

  module At (d : F.ImageData) (c : Q.Calibration d) where
    module Diagram = Compose.Diagram Source.core M.f
      {x = I.source i0} {x′ = I.source i1}
      {y = I.target i0} {y′ = I.target i1}
      {z = Base.target d i0} {z′ = Base.target d i1}
      I.source I.target (Base.target d)
      I.before I.after refl R.after I.face (R.face d c)
      circle-raw carrier-raw F.raw first-reading (transportRefl F.raw)
      using (g₁; first-image; second-image; new; direct-image; composition)

