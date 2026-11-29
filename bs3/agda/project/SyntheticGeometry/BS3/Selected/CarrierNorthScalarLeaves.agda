{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthScalarLeaves where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (not)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreRawBinding as Raw
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameReadingData as Frame
import SyntheticGeometry.BS3.Selected.CarrierNorthChartReadingData as Chart
import SyntheticGeometry.BS3.Selected.CarrierNorthNativeReadingBinding as Native
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneTargetBinding as Plane
import SyntheticGeometry.BS3.Selected.CarrierNorthTargetReadingData as Target
import SyntheticGeometry.BS3.Selected.CarrierNorthScalarTargetWord as Scalar
import SyntheticGeometry.BS3.Selected.DependentReadingUnits as Units

private
  map-three : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'} (f : X → Y)
    {a b c d : X} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    → cong f (p ∙ q ∙ r) ≡ cong f p ∙ cong f q ∙ cong f r
  map-three f p q r = congFunct f p (q ∙ r)
    ∙ cong (cong f p ∙_) (congFunct f q r)

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Raw.Reading input A B e k
  module F = Frame.Reading input A B e k
  module R = Chart.Reading input A B e k
  module N = Native.Reading input A B e k
  module P = Plane.Reading input A B e k
  module S = Target.Reading input A B e k

  module At (edge : T.Edge) where
    module E = Scalar.Reading.At input A B e k edge
    trace : {x y : S.D.Total} → S.D.Data x y → _
    trace r = cong (λ f → f edge) (fst r)
    trace-chart : {x y : P.R.D.Total} → P.R.D.Data x y → _
    trace-chart r = cong (λ f → f edge) (fst r)

    raw = congFunct trace (sym C.Composition.comparison)
      (Units.Family.right C.TargetFill (C.M.map C.first))
    frame = congFunct trace F.front (sym F.Calculation.comparison)
    chart = congFunct trace-chart
      (cong (λ d → R.Q.D.compose (R.Map.map d) R.Q.first) R.first-beta)
      R.Calculation.comparison
    tail = cong sym (map-three trace N.front (sym N.Calculation.comparison)
      (cong (N.D.compose (N.Map.map N.Q.last)) N.edge-data))
    raw-direct = map-three trace (sym P.Composition.comparison)
      (Units.Family.right S.Fill (P.M.map P.first)) (cong P.M.map P.first-beta)
    plane = cong (cong (_∙ E.W.native)) raw-direct
