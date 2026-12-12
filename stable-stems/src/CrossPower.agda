{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossPower where

-- A common power convention for families of suspensions, including
-- large path spaces in the projective delooping.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit; assoc; cong-∙)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; ·-distribʳ; +-zero)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Susp using (Susp; Susp∙; toSusp; north; south; merid; suspFun)
open import CrossQuad using (dbl; quad)

private
  variable ℓ ℓ' : Level

Loops : Type ℓ → Type ℓ
Loops A = typ (Ω (Susp∙ (Susp A)))

power : {A : Type ℓ} {x : A} → ℕ → (x ≡ x) → x ≡ x
power zero u = refl
power (suc n) u = u ∙ power n u

bottom : {A : Type ℓ} → ℕ → Susp A → Loops A
bottom {A = A} k x = power k (toSusp (Susp∙ A) x)

induced : {A : Type ℓ} {B : Type ℓ'} → ℕ → (A → B) → Susp A → Loops B
induced k f x = bottom k (suspFun f x)

private
  add : {A : Type ℓ} {x : A} (m n : ℕ) (u : x ≡ x) →
    power m u ∙ power n u ≡ power (m + n) u
  add zero n u = sym (lUnit _)
  add (suc m) n u = sym (assoc u _ _) ∙ cong (u ∙_) (add m n u)

abstract
  sixteen : {A : Type₀} (k : ℕ) (x : Susp A) →
    quad (quad (bottom k x)) ≡ bottom (16 · k) x
  sixteen {A} k x = cong quad (cong dbl (add k k u) ∙ add k₂ k₂ u)
    ∙ cong dbl (add k₄ k₄ u) ∙ add k₈ k₈ u
    ∙ cong (λ j → power j u) (step 8 (step 4 (step 2 (step 1 (sym (+-zero k))))))
    where
    u : Loops A
    u = toSusp (Susp∙ A) x
    k₂ k₄ k₈ : ℕ
    k₂ = k + k
    k₄ = k₂ + k₂
    k₈ = k₄ + k₄
    step : (a : ℕ) {b : ℕ} → b ≡ a · k → b + b ≡ (a + a) · k
    step a h = cong₂ _+_ h h ∙ ·-distribʳ a a k

  commute : {A : Type ℓ} {B : Type ℓ'} {x : A} (f : A → B) (k : ℕ) (q : x ≡ x) →
    cong f (power k q) ≡ power k (cong f q)
  commute f zero q = refl
  commute f (suc k) q = cong-∙ f q (power k q) ∙ cong (cong f q ∙_) (commute f k q)

  natural : {A : Type ℓ} {B : Type ℓ'} (k : ℕ) (f : A → B) (x : Susp A) →
    cong (suspFun (suspFun f)) (bottom k x) ≡ bottom k (suspFun f x)
  natural {A = A} k f x = commute (suspFun (suspFun f)) k (toSusp (Susp∙ A) x)
    ∙ cong (power k) (cong-∙ (suspFun (suspFun f)) (merid x) (sym (merid north)))
