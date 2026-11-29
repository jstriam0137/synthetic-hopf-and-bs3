{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarCommonPasting where

-- The complete scalar projection of the common-gauge two-map pasting.
-- Both source and reader faces are retained as chosen higher paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

module Diagram {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b c d : X} {z : Y}
  (u : a ≡ b) (v : c ≡ d) (before : a ≡ c) (first : b ≡ d)
  (last : g d ≡ z) (target : g c ≡ z) (common : g b ≡ z)
  (gauge : cong g first ∙ last ≡ common) where

  Source = u ∙ first ≡ before ∙ v
  Reader = cong g v ∙ last ≡ refl ∙ target
  Face = cong g u ∙ common ≡ (cong g before ∙ refl) ∙ target

  assemble : Source → Reader → Face
  assemble source reader = cong (cong g u ∙_) (sym gauge)
    ∙ assoc (cong g u) (cong g first) last
    ∙ cong (_∙ last) (sym (congFunct g u first))
    ∙ cong (λ p → cong g p ∙ last) source
    ∙ cong (_∙ last) (congFunct g before v)
    ∙ sym (assoc (cong g before) (cong g v) last)
    ∙ cong (cong g before ∙_) reader
    ∙ assoc (cong g before) refl target
