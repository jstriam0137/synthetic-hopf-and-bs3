{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProjectivePoles where

-- Pole computations for the selected carrier sweep.  This is the sweep
-- required by the original selected/sweep.patch, rather than the
-- separate baseline associator sweep.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as P
import SyntheticGeometry.BS3.Selected.CarrierColumns as C
import SyntheticGeometry.BS3.Selected.TransverseConeChart as Chart
import SyntheticGeometry.BS3.Selected.OuterColumns as O

private variable ℓA ℓB : Level

module Motion (A : Type ℓA) (f : A → A)
  (h : (q : J.join A A) → J.join→ f f q ≡ q) (B : Type ℓB) where
  module Sweep = P.Motion A f h B using (Sphere; plane; sweep; restricts; module Hemisphere)
  module Draw = C.Draw A f h using (K; Carrier; drawing; carrier-contractible)

  left : (a b : A)
    → h (J.inl a) ≡ J.push (f a) b ∙ sym (J.push a b)
    → Sweep.sweep (J.inl a)
      ≡ J.push (f a) (J.inl b) ∙ sym (J.push a (J.inl b))
  left a b w = cong (cong Sweep.plane) w
    ∙ congFunct Sweep.plane (J.push (f a) b) (sym (J.push a b))

  module AtAxis (k : B) where
    module Hemisphere = Sweep.Hemisphere k using (disk; before; module Inclusion)
    module Inclusion = Hemisphere.Inclusion using (chart)

    disk-tip : Hemisphere.disk (J.inr tt)
      ≡ O.map-column Inclusion.chart (Draw.drawing (J.inr tt))
    disk-tip = transportRefl (Hemisphere.before (J.inr tt))
      ∙ transportRefl (O.map-column Inclusion.chart (Draw.drawing (J.inr tt)))

    local-stationary : Draw.drawing (J.inr tt) .fst ≡ refl
    local-stationary = isProp→isSet (isContr→isProp Draw.carrier-contractible)
      (J.inr tt) (J.inr tt) (Draw.drawing (J.inr tt) .fst) refl

    stationary : Sweep.sweep (J.inr (J.inr k)) ≡ refl
    stationary = cong fst (Sweep.restricts k (J.inr tt) ∙ disk-tip)
      ∙ cong (cong Inclusion.chart) local-stationary

  axis : (k : B) → Sweep.sweep (J.inr (J.inr k)) ≡ refl
  axis k = AtAxis.stationary k
