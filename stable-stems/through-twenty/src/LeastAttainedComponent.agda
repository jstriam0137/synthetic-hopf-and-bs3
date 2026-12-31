{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LeastAttainedComponent where

-- Pick the least component attained by a map of finite component
-- sets. Only the target needs an ordering. The fibres may be large.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
open import Cubical.Data.Nat using (ℕ; discreteℕ; isSetℕ)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Dec∥∥; isDecProp→isFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Relation.Nullary using (Dec)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
import FiniteSelector

module At {X Y : Type₀} {m : ℕ} (f : X → Y) (finite : isFinSet ∥ X ∥₂)
  (labels : ∥ Y ∥₂ ≃ Fin m) (exists : T.∥ X ∥₁) where
  private
    key : ∥ X ∥₂ → ℕ
    key x = fst (fst labels (ST.map f x))

    Has : ℕ → Type₀
    Has n = T.∥ Σ[ x ∈ ∥ X ∥₂ ] key x ≡ n ∥₁

    decide : (n : ℕ) → Dec (Has n)
    decide n = isFinSet→Dec∥∥ (isFinSetΣ (_ , finite)
      (λ x → _ , isDecProp→isFinSet (isSetℕ (key x) n) (discreteℕ (key x) n)))

    least : Σ ℕ Has
    least = FiniteSelector.Scan.first (λ n → n) Has (λ _ → T.squash₁) decide
      (T.map (λ x → key ∣ x ∣₂ , T.∣ ∣ x ∣₂ , refl ∣₁) exists)

  Selected : Type₀
  Selected = Σ[ x ∈ X ] key ∣ x ∣₂ ≡ fst least

  abstract
    attained : T.∥ Selected ∥₁
    attained = T.rec T.squash₁ (λ { (x , e) → witness x e }) (snd least)
      where
      witness : (x : ∥ X ∥₂) → key x ≡ fst least → T.∥ Selected ∥₁
      witness = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
        (λ x e → T.∣ x , e ∣₁)

    same : (p q : Selected) → ∣ f (fst p) ∣₂ ≡ ∣ f (fst q) ∣₂
    same p q = sym (retEq labels _) ∙ cong (invEq labels)
      (toℕ-injective {k = m} (snd p ∙ sym (snd q))) ∙ retEq labels _
