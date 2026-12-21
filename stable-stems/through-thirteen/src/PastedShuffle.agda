{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PastedShuffle where

-- A common change of degree on the two sides of a pointed shuffle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)

module For {A B C J : Pointed₀}
  (t : B →∙ J) (α : A →∙ B) (ψ m d : B →∙ B) (l δ : A →∙ A) where

  β = (ψ ∘∙ d) ∘∙ α

  abstract
    paste : (a : B →∙ J) (b : A →∙ C) (y : C →∙ J) → a ∘∙ α ≡ y ∘∙ b →
      (a ∘∙ m) ∘∙ d ≡ (t ∘∙ ψ) ∘∙ d →
      (b ∘∙ l) ∘∙ δ ≡ const∙ _ _ → (m ∘∙ d) ∘∙ α ≡ α ∘∙ (l ∘∙ δ) →
      t ∘∙ β ≡ const∙ _ _
    paste a b y h p q e = sym (∘∙-assoc t (ψ ∘∙ d) α)
      ∙ cong (_∘∙ α) (sym (∘∙-assoc t ψ d) ∙ sym p ∙ ∘∙-assoc a m d)
      ∙ ∘∙-assoc a (m ∘∙ d) α ∙ cong (a ∘∙_) e ∙ sym (∘∙-assoc a α (l ∘∙ δ))
      ∙ cong (_∘∙ (l ∘∙ δ)) h ∙ ∘∙-assoc y b (l ∘∙ δ)
      ∙ cong (y ∘∙_) (sym (∘∙-assoc b l δ) ∙ q) ∙ snd (post∘∙ A y)

abstract
  recover : {A B J : Pointed₀} (t : B →∙ J) (β : A →∙ B) (f : A →∙ A) (v : A →∙ B) →
    ∥ t ∘∙ β ≡ const∙ _ _ ∥₂ → ∥ β ∘∙ f ≡ v ∥₂ → ∥ t ∘∙ v ≡ const∙ _ _ ∥₂
  recover t β f v = ST.rec2 ST.squash₂ (λ p e → ∣ cong (t ∘∙_) (sym e) ∙ sym (∘∙-assoc t β f)
    ∙ cong (_∘∙ f) p ∙ ΣPathP (refl , sym (rUnit refl)) ∣₂)
