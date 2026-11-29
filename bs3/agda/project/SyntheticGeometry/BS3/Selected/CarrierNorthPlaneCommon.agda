{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthPlaneCommon where

-- The complete native plane/read2 composition over the common circle
-- reading.  All intermediate square endpoints remain named in data′.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Susp as Susp
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.CarrierNorthPlanePasting as Pasting
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Steps
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P
import SyntheticGeometry.BS3.Selected.PathImageDiagramCommon as Common

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module S = Steps.Reading input A B e k using (plane-gauge; module NorthPlane)
  module Fixed = S.NorthPlane using (sequential; raw)

  data′ : P.Pasting
  data′ = Pasting.Reading.data′ input A B e
  ending : P.Pasting.send data′ (P.Pasting.source-end data′)
    ≡ P.Pasting.final-end data′
  ending = Native.Reading.north-adjust input A B e
  common : Canonical.SquareAt {A = A} Susp.north
  common = E.change (S.plane-gauge true i1) (S.plane-gauge false i1)
    (S.plane-gauge true i1) (S.plane-gauge false i1) Fixed.raw
  gauge : Fixed.sequential i1 ≡ common
  gauge t = E.change (S.plane-gauge true t) (S.plane-gauge false t)
    (S.plane-gauge true t) (S.plane-gauge false t) Fixed.raw
  plane : Fixed.sequential i0 ≡ common
  plane = Fixed.sequential ∙ gauge
  new-exact : P.Pasting.sequential data′ ≡ Fixed.sequential
  new-exact = refl
  direct : common ≡ P.Pasting.final-end data′
  direct = Common.Target.direct data′ ending gauge
  comparison : sym plane ∙ cong (P.Pasting.send data′) (P.Pasting.first′ data′)
    ∙ ending ≡ direct
  comparison = sym (cong (λ p → sym (p ∙ gauge)
      ∙ cong (P.Pasting.send data′) (P.Pasting.first′ data′) ∙ ending) new-exact)
    ∙ Common.Target.comparison data′ ending gauge
