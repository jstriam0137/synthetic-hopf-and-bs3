{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarTargetReaderWord where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

-- Project each step in the two complete-reader comparisons at one edge.
-- The direct circle comparison δ remains a path between paths.
module Construction {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'} (g : X → Y)
  {x₀ x₁ x₂ x₃ : X} {y : Y}
  (a : x₀ ≡ x₁) (b : x₁ ≡ x₂) (n : x₂ ≡ x₃)
  (u : x₁ ≡ x₃) (normalize : b ∙ n ≡ u)
  (v w : g x₃ ≡ y) (edge-change : v ≡ w)
  (d : x₀ ≡ x₂) where

  ga = cong g a
  gb = cong g b
  gn = cong g n
  gu = cong g u
  native = gn ∙ v

  raw : ga ∙ refl ≡ ga
  raw = sym refl ∙ sym (rUnit ga)

  frame : gu ∙ w ≡ gu ∙ w
  frame = refl ∙ sym refl

  tail : gn ∙ w ≡ native
  tail = sym (refl ∙ sym refl ∙ cong (gn ∙_) edge-change)

  chart : a ∙ b ≡ a ∙ b
  chart = refl ∙ refl

  core : (ga ∙ refl) ∙ (gu ∙ w) ≡ cong g (a ∙ b) ∙ native
  core = cong₂ _∙_ raw frame
    ∙ cong (_∙ (gu ∙ w)) refl
    ∙ cong (λ r → ga ∙ (cong g r ∙ w)) (sym normalize)
    ∙ cong (λ r → ga ∙ (r ∙ w)) (congFunct g b n)
    ∙ cong (ga ∙_) (sym (assoc gb gn w))
    ∙ cong (λ r → ga ∙ (gb ∙ r)) tail
    ∙ assoc ga gb native
    ∙ cong (_∙ native) (sym (congFunct g a b))
    ∙ cong (λ r → cong g r ∙ native) chart

  plane : (cong g d ∙ refl) ∙ native ≡ cong g d ∙ native
  plane = cong (_∙ native) (sym refl ∙ sym (rUnit (cong g d)) ∙ refl)

  word : d ≡ a ∙ b → (ga ∙ refl) ∙ (gu ∙ w) ≡ (cong g d ∙ refl) ∙ native
  word δ = core ∙ sym (cong (λ r → cong g r ∙ native) δ) ∙ sym plane
