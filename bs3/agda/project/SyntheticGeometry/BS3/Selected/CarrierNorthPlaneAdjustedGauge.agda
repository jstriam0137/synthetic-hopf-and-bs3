{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthPlaneAdjustedGauge where

-- Exact componentwise final-gauge binding for the native plane route.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneCommon as Route
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneAdjustedData as Data

gauge : (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B)
  → Data.Reading.Image.adjustment input A B e k ≡ Route.Reading.gauge input A B e k
gauge input A B e k = refl
