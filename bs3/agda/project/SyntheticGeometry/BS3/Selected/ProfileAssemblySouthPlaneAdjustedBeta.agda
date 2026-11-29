{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouthPlaneAdjustedBeta where

-- The fixed plane route is the exact source of the adjusted-image law.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneCommon as Route
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneAdjustedData as Data
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneAdjustedGauge as Gauge
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram as Diagram
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneLaw as Law

source : (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B)
  → Route.Reading.direct input A B e k
    ≡ Data.Reading.Image.original input A B e k
source input A B e k = sym (cong
  (λ p → sym p ∙ Diagram.Reading.Diagram.direct-image input A B e
    ∙ Law.cell input A B e)
  (Gauge.gauge input A B e k))
