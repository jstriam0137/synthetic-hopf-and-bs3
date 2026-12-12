{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineLiftRange where

-- Lift extensions of the marked projective line back down through
-- the stable range. Only the ten-dimensional lifting problem is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; invEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω^→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.ProjectiveExtension using (module CP; line; total)
open import HigherLoopComparison using (incl)
open import HigherLoopTarget using (Y)

Extend : {A : Type₀} → (S₊ 2 → A) → Type₀
Extend {A} f = T.∥ Σ[ g ∈ (CP.HP 5 → A) ] ((z : CP.HP 1) → g (incl z) ≡ f (fst line z)) ∥₁

private
  dim-unit : (n : ℕ) → Dim.Dimension ℓ-zero n Cubical.Data.Unit.Unit
  dim-unit zero = Dim.unit
  dim-unit (suc n) = Dim.weaken (dim-unit n)

  dim : (n : ℕ) → Dim.Dimension ℓ-zero (n + n) (CP.HP n)
  dim zero = Dim.along-equiv (invEquiv CP.HP0-equiv) Dim.unit
  dim (suc n) = subst (λ j → Dim.Dimension ℓ-zero j (CP.HP (suc n)))
    (cong suc (sym (Cubical.Data.Nat.+-suc n n)))
    (Dim.along-equiv (invEquiv (CP.Successor.successor n))
      (Dim.pushout (suc (n + n)) (CP.projection n) (λ _ → tt)
        (Dim.along-equiv (invEquiv (total n)) (Dim.sphere _))
        (Dim.weaken (Dim.weaken (dim n))) (dim-unit _)))

abstract
  descend : {A B : Type₀} (u : A → B) → isConnectedFun 11 u →
    (f : S₊ 2 → A) → Extend (u ∘ f) → Extend f
  descend u c f = T.rec T.squash₁ λ { (g , eq) → T.rec T.squash₁
    (λ lift' → T.map (λ h → (λ z → fst (lift' z)) , λ x → cong fst (h x))
      (dim 1 (λ x → lift' (incl x) ≡ (f (fst line x) , sym (eq x)))
        (λ x → isConnectedSubtr 3 7 (isConnectedPath 10 (c (g (incl x))) _ _))))
    (dim 5 (λ z → fiber u (g z)) (λ z → c (g z))) }

Stage : ℕ → Pointed₀
Stage n = (Ω^ n) (S₊∙ (2 + n))

step : (n : ℕ) → Stage n →∙ (Ω^ n) (Ω (S₊∙ (3 + n)))
step n = Ω^→ n (toSuspPointed (S₊∙ (2 + n)))

up : Y →∙ Stage 14
up = step 13 ∘∙ (step 12 ∘∙ (step 11 ∘∙ (step 10 ∘∙ (step 9 ∘∙ (step 8 ∘∙ step 7)))))

private
  reduce : (n d : ℕ) → (suc (suc n) + suc (suc n)) Cubical.Data.Nat.∸ n ≡ d + 11 →
    (f : S₊ 2 → typ (Stage n)) → Extend (fst (step n) ∘ f) → Extend f
  reduce n d p = descend (fst (step n)) (isConnectedFunSubtr 11 d _
    (subst (λ j → isConnectedFun j (fst (step n))) p
      (isConnectedΩ^→ _ n (toSuspPointed (S₊∙ (2 + n)))
        (isConnectedσ (suc n) {A = S₊∙ (2 + n)} (sphereConnected (2 + n))))))

abstract
  lower-seven : (f : S₊ 2 → typ Y) → Extend (fst up ∘ f) → Extend f
  lower-seven f h = reduce 7 0 refl f (reduce 8 1 refl f₈ (reduce 9 2 refl f₉
    (reduce 10 3 refl f₁₀ (reduce 11 4 refl f₁₁
      (reduce 12 5 refl f₁₂ (reduce 13 6 refl f₁₃ h))))))
    where
    f₈ : S₊ 2 → typ (Stage 8)
    f₈ = fst (step 7) ∘ f
    f₉ : S₊ 2 → typ (Stage 9)
    f₉ = fst (step 8) ∘ f₈
    f₁₀ : S₊ 2 → typ (Stage 10)
    f₁₀ = fst (step 9) ∘ f₉
    f₁₁ : S₊ 2 → typ (Stage 11)
    f₁₁ = fst (step 10) ∘ f₁₀
    f₁₂ : S₊ 2 → typ (Stage 12)
    f₁₂ = fst (step 11) ∘ f₁₁
    f₁₃ : S₊ 2 → typ (Stage 13)
    f₁₃ = fst (step 12) ∘ f₁₂
