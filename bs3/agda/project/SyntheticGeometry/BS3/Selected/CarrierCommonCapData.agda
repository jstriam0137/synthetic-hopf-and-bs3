{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierCommonCapData where

-- The fixed source-circle and common-circle square/cap data, independent
-- of any derived carrier-to-common marking comparison. These definitions
-- are exact copies of the original fixed data; no cap choice is changed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierSourceCaps as SourceCaps
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Circle
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.ConeReader as Reader

module CircleSource (input : Signed.Info not) where
  module P = Panel.Motion input
  module C = Circle.Source input
  module Existing = SourceCaps.Source input

  circle-boundary : T.Boundary (J.join Bool Bool)
  circle-boundary = J.inl true , J.inl false , C.leg true , C.leg false
  circle-caps : T.Caps circle-boundary
  circle-caps = (C.circle-native true , C.north-cap) , (C.circle-native false , C.south-cap)

  observation : Reader.Observation P.Draw.Carrier
  observation = P.n , P.s , P.leg
  core-mark : T.post P.Draw.core circle-boundary ≡ T.boundary observation
  core-mark t = P.n , P.s , Existing.leg-mark true t , Existing.leg-mark false t

  caps : T.Caps (T.boundary observation)
  caps = T.action P.Draw.core core-mark circle-caps

module Common (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) where
  module Source = CircleSource input
  module L = U.Longitude A B e
  module P = Sweep.Motion Bool not (input .fst) B
  Y = S.Susp (S.Susp A)
  map : J.join Bool Bool → Y
  map = L.read2 ∘ P.plane

  leg : Bool → Path Y S.north S.south
  leg b = S.merid (L.read (J.inl b))
  boundary : T.Boundary Y
  boundary = S.north , S.south , leg true , leg false
  reads : (b : Bool) → cong map (Source.C.leg b) ≡ leg b
  reads b = congFunct map (J.push true b) (sym (J.push false b))
    ∙ sym (rUnit (leg b))
  marking : T.post map Source.circle-boundary ≡ boundary
  marking t = S.north , S.south , reads true t , reads false t
  caps : T.Caps boundary
  caps = T.action map marking Source.circle-caps

