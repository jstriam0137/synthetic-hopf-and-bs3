{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PackedScalarReaderWord where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ScalarTargetReaderWord as Old
import SyntheticGeometry.BS3.Selected.PackedReaderWords as P

-- Project each step in the two complete-reader comparisons at one edge.
-- The direct circle comparison δ remains a path between paths.
module Construction {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'} (g : X → Y)
  {x₀ x₁ x₂ x₃ : X} {y : Y}
  (a : x₀ ≡ x₁) (b : x₁ ≡ x₂) (n : x₂ ≡ x₃)
  (u : x₁ ≡ x₃) (normalize : b ∙ n ≡ u)
  (v w : g x₃ ≡ y) (edge-change : v ≡ w)
  (d : x₀ ≡ x₂) where

  open Old.Construction g a b n u normalize v w edge-change d

  packed-core : (ga ∙ refl) ∙ (gu ∙ w) ≡ cong g (a ∙ b) ∙ native
  packed-core = P.pack9
    (cong₂ _∙_ raw frame)
    (cong (_∙ (gu ∙ w)) refl)
    (cong (λ r → ga ∙ (cong g r ∙ w)) (sym normalize))
    (cong (λ r → ga ∙ (r ∙ w)) (congFunct g b n))
    (cong (ga ∙_) (sym (assoc gb gn w)))
    (cong (λ r → ga ∙ (gb ∙ r)) tail)
    (assoc ga gb native)
    (cong (_∙ native) (sym (congFunct g a b)))
    (cong (λ r → cong g r ∙ native) chart)

  private
    core-expansion : packed-core ≡ core
    core-expansion = P.expand9
      (cong₂ _∙_ raw frame)
      (cong (_∙ (gu ∙ w)) refl)
      (cong (λ r → ga ∙ (cong g r ∙ w)) (sym normalize))
      (cong (λ r → ga ∙ (r ∙ w)) (congFunct g b n))
      (cong (ga ∙_) (sym (assoc gb gn w)))
      (cong (λ r → ga ∙ (gb ∙ r)) tail)
      (assoc ga gb native)
      (cong (_∙ native) (sym (congFunct g a b)))
      (cong (λ r → cong g r ∙ native) chart)

  packed-word : (δ : d ≡ a ∙ b) → (ga ∙ refl) ∙ (gu ∙ w) ≡ (cong g d ∙ refl) ∙ native
  packed-word δ = P.pack3 packed-core (sym (cong (λ r → cong g r ∙ native) δ)) (sym plane)

  expansion : (δ : d ≡ a ∙ b) → packed-word δ ≡ word δ
  expansion δ = P.expand3 packed-core _ _ ∙ cong (_∙ (sym (cong (λ r → cong g r ∙ native) δ) ∙ sym plane)) core-expansion
