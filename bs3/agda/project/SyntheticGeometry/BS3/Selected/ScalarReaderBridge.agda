{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarReaderBridge where

-- The shared-gauge bridge as an explicit function of the two complete
-- reader calibrations. Its source faces and all endpoint units remain.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ScalarOutgoingGaugeSolver as Outgoing
import SyntheticGeometry.BS3.Selected.ScalarPastingGaugeTail as Incoming

module Reading {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b c d : X} {z : Y}
  (u : a ≡ b) (v : c ≡ d) (before : a ≡ c) (first : b ≡ d)
  (last : g d ≡ z) (out-target : g d ≡ z) (in-target : g c ≡ z)
  (out-source : refl ∙ first ≡ first ∙ refl)
  (in-source : u ∙ first ≡ before ∙ v) where

  Out = refl ∙ last ≡ out-target
  In = cong g v ∙ (last ∙ refl) ≡ in-target
  raw = cong g first ∙ last
  out-end = (cong g first ∙ refl) ∙ out-target
  in-end = (cong g before ∙ refl) ∙ in-target
  out-tail : Out → refl ∙ raw ≡ out-end
  out-tail calibration = Outgoing.Pasting.tail g first last out-target raw out-source calibration
  reader : In → cong g v ∙ last ≡ refl ∙ in-target
  reader calibration = cong (cong g v ∙_) (rUnit last) ∙ calibration ∙ lUnit in-target
  in-tail : In → cong g u ∙ raw ≡ in-end
  in-tail calibration = Incoming.Diagram.tail g u v before first last in-target in-source (reader calibration)
  bridge : Out → In → cong g u ∙ out-end ≡ in-end
  bridge outgoing incoming = sym (cong (cong g u ∙_) (out-tail outgoing))
    ∙ cong (cong g u ∙_) (sym (lUnit raw)) ∙ in-tail incoming
