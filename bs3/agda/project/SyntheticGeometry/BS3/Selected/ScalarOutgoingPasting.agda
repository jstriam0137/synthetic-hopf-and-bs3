{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarOutgoingPasting where

-- The exact outgoing projection of the common-gauge two-map pasting.
-- Moving a chosen endpoint reading cancels only when its entire path is
-- carried simultaneously in the common gauge and calibration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

module Diagram {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b : X} {z : Y} (first : a ≡ b)
  (last target : g b ≡ z) (common : g a ≡ z) where
  Source = refl ∙ first ≡ first ∙ refl
  Calibration = refl ∙ last ≡ target
  Face = refl ∙ common ≡ (cong g first ∙ refl) ∙ target
  Gauge = cong g first ∙ last ≡ common

  reader : Calibration → refl ∙ last ≡ refl ∙ target
  reader calibration = refl ∙ calibration ∙ lUnit target
  assemble : Gauge → Source → Calibration → Face
  assemble gauge source calibration = cong (refl ∙_) (sym gauge)
    ∙ assoc refl (cong g first) last
    ∙ cong (_∙ last) (sym (congFunct g refl first))
    ∙ cong (λ p → cong g p ∙ last) source
    ∙ cong (_∙ last) (congFunct g first refl)
    ∙ sym (assoc (cong g first) refl last)
    ∙ cong (cong g first ∙_) (reader calibration)
    ∙ assoc (cong g first) refl target

module Move {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b : X} {z : Y} (first : a ≡ b)
  (last target : g b ≡ z) (common : g a ≡ z)
  (source : refl ∙ first ≡ first ∙ refl)
  (reading : last ≡ target) (gauge : cong g first ∙ target ≡ common) where
  module Before = Diagram g first last target common
  module After = Diagram g first target target common

  comparison : Before.assemble
      (cong (cong g first ∙_) reading ∙ gauge) source
      (sym (lUnit last) ∙ reading)
    ≡ After.assemble gauge source (sym (lUnit target))
  comparison = (λ t → Diagram.assemble g first (reading t) target common
      (cong (cong g first ∙_) (λ j → reading (t ∨ j)) ∙ gauge)
      source (sym (lUnit (reading t)) ∙ (λ j → reading (t ∨ j))))
    ∙ cong₂ (λ p q → After.assemble p source q)
      (sym (lUnit gauge)) (sym (rUnit (sym (lUnit target))))
