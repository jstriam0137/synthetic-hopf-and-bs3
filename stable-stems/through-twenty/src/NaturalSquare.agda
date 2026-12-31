{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NaturalSquare where

-- Move a commuting square of nullhomotopies along a prism.
-- Only the two maps at the source need to be equivalences.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.Equiv.Properties using (preCompEquiv; congEquiv)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; assoc; rUnit)
open import Cubical.Foundations.Path using (Square→compPath)
open import TrackDifference using (_∼_)

private
  variable X Y A : Type₀

  abstract
    lift-track : (e : X ≃ Y) (f : Y → A) (a : A) (p : (f ∘ fst e) ∼ (λ _ → a)) →
      Σ[ q ∈ f ∼ (λ _ → a) ] ((x : X) → q (fst e x) ≡ p x)
    lift-track e f a p = funExt⁻ (invEq E (funExt p)) , funExt⁻ (λ i → funExt⁻ (secEq E (funExt p) i))
      where
      E : (f ≡ (λ _ → a)) ≃ (f ∘ fst e ≡ (λ _ → a))
      E = congEquiv (preCompEquiv e)

    follow : {f : X → Y} {a : Y} (p : f ∼ (λ _ → a)) {x y : X} (v : x ≡ y) →
      p x ≡ cong f v ∙ p y
    follow p v = rUnit _ ∙ sym (Square→compPath (λ i → p (v i)))

    paste : {a b c d e f g : X} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e)
      (u : a ≡ f) (v : f ≡ g) (w : g ≡ d) →
      p ∙ q ∙ r ≡ u ∙ v ∙ w →
      p ∙ q ∙ r ∙ s ≡ u ∙ v ∙ w ∙ s
    paste p q r s u v w z = cong (p ∙_) (assoc q r s) ∙ assoc _ _ _
      ∙ cong (_∙ s) z ∙ sym (assoc _ _ _) ∙ cong (u ∙_) (sym (assoc _ _ _))

module Transfer
  {X₀ X₁ Y₀ Y₁ A₀ A₁ B₀ B₁ : Type₀}
  (t₀ : X₀ → Y₀) (t₁ : X₁ → Y₁) (a : X₁ → X₀) (g : Y₁ → Y₀)
  (s₀ : A₀ → B₀) (s₁ : A₁ → B₁) (f : A₁ → A₀) (k : B₁ → B₀)
  (e₀ : A₀ ≃ X₀) (e₁ : A₁ ≃ X₁) (b₀ : B₀ → Y₀) (b₁ : B₁ → Y₁)
  (l : (g ∘ t₁) ∼ (t₀ ∘ a)) (r : (k ∘ s₁) ∼ (s₀ ∘ f))
  (p : (a ∘ fst e₁) ∼ (fst e₀ ∘ f)) (q : (g ∘ b₁) ∼ (b₀ ∘ k))
  (h₀ : (t₀ ∘ fst e₀) ∼ (b₀ ∘ s₀)) (h₁ : (t₁ ∘ fst e₁) ∼ (b₁ ∘ s₁))
  (cube : (x : A₁) → l (fst e₁ x) ∙ cong t₀ (p x) ∙ h₀ (f x) ≡
    cong g (h₁ x) ∙ q (s₁ x) ∙ cong b₀ (r x))
  (v : B₁) (u₀ : s₀ ∼ (λ _ → k v)) (u₁ : s₁ ∼ (λ _ → v))
  (coherent : (x : A₁) → r x ∙ u₀ (f x) ≡ cong k (u₁ x)) where

  private
    x₀ = lift-track e₀ t₀ (b₀ (k v)) (λ y → h₀ y ∙ cong b₀ (u₀ y))
    x₁ = lift-track e₁ t₁ (b₁ v) (λ y → h₁ y ∙ cong b₁ (u₁ y))

  low = fst x₀
  high = fst x₁

  private
    abstract
      at : (x : A₁) → l (fst e₁ x) ∙ low (a (fst e₁ x)) ≡ cong g (high (fst e₁ x)) ∙ q v
      at x = cong (l (fst e₁ x) ∙_) (follow low (p x) ∙ cong (cong t₀ (p x) ∙_) (snd x₀ (f x)))
        ∙ paste _ _ _ _ _ _ _ (cube x)
        ∙ cong (cong g (h₁ x) ∙_) (cong (q (s₁ x) ∙_)
          (sym (cong-∙ b₀ (r x) (u₀ (f x))) ∙ cong (cong b₀) (coherent x))
          ∙ sym (Square→compPath (λ i → q (u₁ x i))))
        ∙ assoc _ _ _
        ∙ cong (_∙ q v) (sym (cong-∙ g (h₁ x) (cong b₁ (u₁ x))) ∙ cong (cong g) (sym (snd x₁ x)))

  abstract
    result : (x : X₁) → l x ∙ low (a x) ≡ cong g (high x) ∙ q v
    result x = subst (λ y → l y ∙ low (a y) ≡ cong g (high y) ∙ q v)
      (secEq e₁ x) (at (invEq e₁ x))
