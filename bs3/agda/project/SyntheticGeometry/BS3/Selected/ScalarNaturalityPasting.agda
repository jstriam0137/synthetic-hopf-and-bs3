{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarNaturalityPasting where

-- The literal seven-step scalar projection of TwoMaps.pasted.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws

module Two {ℓX ℓY ℓZ} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z)
  {x₀ x₁ : X} {y₀ y₁ : Y} {z₀ z₁ : Z}
  (u : x₀ ≡ x₁) (v : y₀ ≡ y₁) (w : z₀ ≡ z₁)
  (a₀ : f x₀ ≡ y₀) (a₁ : f x₁ ≡ y₁)
  (b₀ : g y₀ ≡ z₀) (b₁ : g y₁ ≡ z₁)
  (α : cong f u ∙ a₁ ≡ a₀ ∙ v)
  (β : cong g v ∙ b₁ ≡ b₀ ∙ w) where
  pasted : cong (g ∘ f) u ∙ (cong g a₁ ∙ b₁)
    ≡ (cong g a₀ ∙ b₀) ∙ w
  pasted = assoc (cong (g ∘ f) u) (cong g a₁) b₁
    ∙ cong (_∙ b₁) (sym (congFunct g (cong f u) a₁))
    ∙ cong (λ p → cong g p ∙ b₁) α
    ∙ cong (_∙ b₁) (congFunct g a₀ v)
    ∙ sym (assoc (cong g a₀) (cong g v) b₁)
    ∙ cong (cong g a₀ ∙_) β
    ∙ assoc (cong g a₀) b₀ w

module Three {ℓX ℓY ℓZ ℓW} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ} {W : Type ℓW}
  (f : X → Y) (g : Y → Z) (h : Z → W)
  {x₀ x₁ : X} {y₀ y₁ : Y} {z₀ z₁ : Z} {w₀ w₁ : W}
  (u : x₀ ≡ x₁) (v : y₀ ≡ y₁) (w : z₀ ≡ z₁) (z : w₀ ≡ w₁)
  (a₀ : f x₀ ≡ y₀) (a₁ : f x₁ ≡ y₁)
  (b₀ : g y₀ ≡ z₀) (b₁ : g y₁ ≡ z₁)
  (c₀ : h z₀ ≡ w₀) (c₁ : h z₁ ≡ w₁)
  (α : cong f u ∙ a₁ ≡ a₀ ∙ v)
  (β : cong g v ∙ b₁ ≡ b₀ ∙ w)
  (γ : cong h w ∙ c₁ ≡ c₀ ∙ z) where
  left = Two.pasted (g ∘ f) h u w z
    (cong g a₀ ∙ b₀) (cong g a₁ ∙ b₁) c₀ c₁
    (Two.pasted f g u v w a₀ a₁ b₀ b₁ α β) γ
  right = Two.pasted f (h ∘ g) u v z a₀ a₁
    (cong h b₀ ∙ c₀) (cong h b₁ ∙ c₁)
    α (Two.pasted g h v w z b₀ b₁ c₀ c₁ β γ)
  δ₀ : cong h (cong g a₀ ∙ b₀) ∙ c₀
    ≡ cong (h ∘ g) a₀ ∙ (cong h b₀ ∙ c₀)
  δ₀ = cong (_∙ c₀) (congFunct h (cong g a₀) b₀)
    ∙ sym (assoc (cong (h ∘ g) a₀) (cong h b₀) c₀)
  δ₁ : cong h (cong g a₁ ∙ b₁) ∙ c₁
    ≡ cong (h ∘ g) a₁ ∙ (cong h b₁ ∙ c₁)
  δ₁ = cong (_∙ c₁) (congFunct h (cong g a₁) b₁)
    ∙ sym (assoc (cong (h ∘ g) a₁) (cong h b₁) c₁)
  Statement : Type ℓW
  Statement = cong (cong (h ∘ g ∘ f) u ∙_) δ₁ ∙ right
    ≡ left ∙ cong (_∙ z) δ₀
