{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteDiagonalCardinality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (lt; eq)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isDecProp→isFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet⊎)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv; card↪Inequality')
import Cubical.HITs.PropositionalTruncation as PT

product : (ℕ → ℕ) → ℕ → ℕ → ℕ
product size j zero = 1
product size j (suc k) = product size (suc j) k · size j
private
  powers : ∀ a b → 2 ^ a · 2 ^ b ≡ 2 ^ (a + b)
  powers zero b = ·-identityˡ (2 ^ b)
  powers (suc a) b = sym (·-assoc 2 (2 ^ a) (2 ^ b)) ∙ cong (2 ·_) (powers a b)

module At (X : FinSet ℓ-zero) (order : X .fst → ℕ) where
  Row : ℕ → FinSet ℓ-zero
  Row r = _ , isFinSetΣ X (λ x → (order x ≡ r) , isDecProp→isFinSet (isSetℕ _ _) (discreteℕ _ _))
  private
    Tail : ℕ → FinSet ℓ-zero
    Tail j = _ , isFinSetΣ X (λ x → (j ≤ order x) , isDecProp→isFinSet isProp≤ (≤Dec _ _))
    module Next (j : ℕ) where
      Split = Tail (suc j) .fst ⊎ Row j .fst
      include : Split → Tail j .fst
      include (inl (x , bound)) = x , ≤-trans ≤-sucℕ bound
      include (inr (x , p)) = x , subst (j ≤_) (sym p) ≤-refl
      private
        distinct : ∀ (v : Tail (suc j) .fst) (w : Row j .fst) → v .fst ≡ w .fst → Empty.⊥
        distinct v w p = <→≢ (v .snd) (sym (cong order p ∙ w .snd))
        separates : ∀ {a b} → include a ≡ include b → a ≡ b
        separates {inl v} {inl w} e = cong inl (Σ≡Prop (λ _ → isProp≤) (cong fst e))
        separates {inr v} {inr w} e = cong inr (Σ≡Prop (λ _ → isSetℕ _ _) (cong fst e))
        separates {inl v} {inr w} e = Empty.rec (distinct v w (cong fst e))
        separates {inr v} {inl w} e = Empty.rec (distinct w v (sym (cong fst e)))
      count : card (Tail (suc j)) + card (Row j) ≤ card (Tail j)
      count = card↪Inequality' (_ , isFinSet⊎ (Tail (suc j)) (Row j)) (Tail j) include
        (injEmbedding (isFinSet→isSet (Tail j .snd)) separates)
    entire : card (Tail 0) ≡ card X
    entire = cardEquiv (Tail 0) X PT.∣ isoToEquiv (iso fst (λ x → x , zero-≤) (λ _ → refl)
      (λ _ → Σ≡Prop (λ _ → isProp≤) refl)) ∣₁

  bound : (size : ℕ → ℕ) (m : ℕ) → (∀ j → j < m → size j ≤ 2 ^ card (Row j))
    → product size 0 m ≤ 2 ^ card X
  bound size m rows = subst (product size 0 m ≤_) (cong (2 ^_) entire) (rec 0 m (≤-reflexive (+-zero m)))
    where
    rec : ∀ j k → k + j ≤ m → product size j k ≤ 2 ^ card (Tail j)
    rec j zero p = 0<^ _
    rec j (suc k) p = ≤-trans (≤-·ʳ {k = size j} (rec (suc j) k (subst (_≤ m) (sym (+-suc k j)) p)))
      (≤-trans (≤-·ˡ {k = 2 ^ card (Tail (suc j))} (rows j (≤-trans (suc-≤-suc ≤SumRight) p)))
        (subst (_≤ 2 ^ card (Tail j)) (sym (powers (card (Tail (suc j))) (card (Row j))))
          (≤-^ˡ {k = 1} (Next.count j))))
