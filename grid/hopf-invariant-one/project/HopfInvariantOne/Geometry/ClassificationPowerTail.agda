{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ClassificationPowerTail where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _^_; injSuc; predℕ; suc-predℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty as E using (⊥; isProp⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Target
open import HopfInvariantOne.Geometry.PrimaryReduction using (sphere-degree-plus-one-is-power)

large-degree : ℕ → ℕ
large-degree = λ k → 2 ^ (4 + k)
dimension : ℕ → ℕ
dimension = λ k → predℕ (large-degree k)

private
  restores : (k : ℕ) → suc (dimension k) ≡ large-degree k
  restores k = sym (suc-predℕ _ (λ p → ¬-<-zero (subst (0 <_) p (0<^ {m = 1} (4 + k)))))
  at-least : ∀ {n} (k : ℕ) → suc n ≡ large-degree k → 15 ≤ n
  at-least k p = pred-≤-pred (subst (16 ≤_) (sym p) (≤-^ˡ {m = 4} {n = 4 + k} {k = 1} ≤SumLeft))

alternative : (n : ℕ) → HSpace (S₊∙ n) → AllowedDimension n ⊎ (Σ[ k ∈ ℕ ] suc n ≡ large-degree k)
alternative n h with sphere-degree-plus-one-is-power n h
... | zero , p = inl PT.∣ inl (injSuc p) ∣₁
... | suc zero , p = inl PT.∣ inr (inl (injSuc p)) ∣₁
... | suc (suc zero) , p = inl PT.∣ inr (inr (inl (injSuc p))) ∣₁
... | suc (suc (suc zero)) , p = inl PT.∣ inr (inr (inr (injSuc p))) ∣₁
... | suc (suc (suc (suc k))) , p = inr (k , p)

below-fifteen : (n : ℕ) → n < 15 → HSpace (S₊∙ n) → AllowedDimension n
below-fifteen n small h with alternative n h
... | inl q = q
... | inr (k , p) = E.rec (<-irrefl (<≤-trans small (at-least k p)))

private
  allowed-small : (n : ℕ) → AllowedDimension n → n < 15
  allowed-small n = PT.rec isProp≤ λ where
    (inl p) → subst (_< 15) (sym p) (14 , refl)
    (inr (inl p)) → subst (_< 15) (sym p) (13 , refl)
    (inr (inr (inl p))) → subst (_< 15) (sym p) (11 , refl)
    (inr (inr (inr p))) → subst (_< 15) (sym p) (7 , refl)

HighPowerExclusion : Type
HighPowerExclusion = (k : ℕ) → HSpace (S₊∙ (dimension k)) → ⊥

to-exclusion : HopfInvariantOneStatement → HighPowerExclusion
to-exclusion goal k h = <-irrefl (<≤-trans (allowed-small _ (goal _ h)) (at-least k (restores k)))

from-exclusion : HighPowerExclusion → HopfInvariantOneStatement
from-exclusion exclude n h with alternative n h
... | inl q = q
... | inr (k , p) = E.rec (exclude k (subst (λ t → HSpace (S₊∙ t)) (cong predℕ p) h))

classification-equivalence : HopfInvariantOneStatement ≃ HighPowerExclusion
classification-equivalence = propBiimpl→Equiv
  (isPropΠ λ n → isPropΠ λ h → isPropAllowedDimension n)
  (isPropΠ λ k → isPropΠ λ h → isProp⊥)
  to-exclusion from-exclusion
