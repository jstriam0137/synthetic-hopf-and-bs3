{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouthPlaneAdjustedImage where

-- Flat readback of the exact native normalizer with common final gauge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneCommon as Route
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneAdjustedData as Data
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthPlaneAdjustedBeta as Beta

exact : (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B)
  → Route.Reading.direct input A B e k ≡ Data.Reading.Image.image input A B e k
exact input A B e k = Beta.source input A B e k
  ∙ Data.Reading.Image.comparison input A B e k
