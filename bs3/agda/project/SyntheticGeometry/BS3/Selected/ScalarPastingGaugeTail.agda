{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarPastingGaugeTail where

-- The exact seven-term suffix of scalar naturality pasting. It is
-- independent of the common gauge and retains both supplied faces.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ScalarCommonPasting as Common

module Diagram {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b c d : X} {z : Y}
  (u : a ≡ b) (v : c ≡ d) (before : a ≡ c) (first : b ≡ d)
  (last : g d ≡ z) (target : g c ≡ z)
  (source : u ∙ first ≡ before ∙ v)
  (reader : cong g v ∙ last ≡ refl ∙ target) where

  tail : cong g u ∙ (cong g first ∙ last) ≡ (cong g before ∙ refl) ∙ target
  tail = assoc (cong g u) (cong g first) last
    ∙ cong (_∙ last) (sym (congFunct g u first))
    ∙ cong (λ p → cong g p ∙ last) source
    ∙ cong (_∙ last) (congFunct g before v)
    ∙ sym (assoc (cong g before) (cong g v) last)
    ∙ cong (cong g before ∙_) reader
    ∙ assoc (cong g before) refl target

  factor : (common : g b ≡ z) (gauge : cong g first ∙ last ≡ common)
    → Common.Diagram.assemble g u v before first last target common gauge source reader
      ≡ cong (cong g u ∙_) (sym gauge) ∙ tail
  factor common gauge = refl
