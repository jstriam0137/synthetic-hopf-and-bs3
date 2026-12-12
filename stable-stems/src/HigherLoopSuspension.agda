{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherLoopSuspension where

-- The adjoint of the identity on the iterated suspension, with
-- the same meridian and basepoint conventions as suspMapπ'Hom.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; cong-∙)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'; botᵣ)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import HigherLoopTarget using (B; W)

Target : ℕ → Pointed₀ → Pointed₀
Target zero A = A
Target (suc k) A = Ω (Target k (Susp∙ (typ A)))

raise : (k : ℕ) (A : Pointed₀) → A →∙ Target k A
raise zero A = idfun∙ A
raise (suc k) A = Ω→ (raise k (Susp∙ (typ A))) ∘∙ toSuspPointed A

ρ : S₊∙ 3 →∙ B
ρ = raise 6 (S₊∙ 3)

abstract
  j : L → W
  j = fst (Ω→ ρ)

  j-eq : (x : L) → j x ≡ fst (Ω→ ρ) x
  j-eq x = refl

iterate : (A : Pointed₀) → ℕ → typ (Ω A) → typ (Ω A)
iterate A zero y = refl
iterate A (suc n) y = y ∙ iterate A n y

times : ℕ → W → W
times = iterate B

abstract
  j-power : (n : ℕ) (x : L) → j (power n x) ≡ times n (j x)
  j-power zero x = snd (Ω→ ρ)
  j-power (suc n) x = Ω→pres∙ ρ x (power n x) ∙ cong (j x ∙_) (j-power n x)

stabilize : π' 10 (S₊∙ 3) → π' 16 (S₊∙ 9)
stabilize = suspMapπ' 14 {S₊∙ 8} ∘ suspMapπ' 13 {S₊∙ 7}
  ∘ suspMapπ' 12 {S₊∙ 6} ∘ suspMapπ' 11 {S₊∙ 5}
  ∘ suspMapπ' 10 {S₊∙ 4} ∘ suspMapπ' 9 {S₊∙ 3}

private
  undo : {C : Type₀} {c d : C} (p : c ≡ d) (q : c ≡ c) → sym p ∙∙ q ∙∙ p ≡ refl → q ≡ refl
  undo {C} {c} p q = J (λ d r → sym r ∙∙ q ∙∙ r ≡ refl → q ≡ refl)
    (λ h → (λ i → doubleCompPath-filler refl q refl i) ∙ h) p

  abstract
    step : {A : Pointed₀} (k n : ℕ) (f : S₊∙ (suc n) →∙ A) →
      ((x : S₊ (suc n)) → fst (raise (suc k) A) (fst f x) ≡ refl) →
      ((x : S₊ (suc (suc n))) → fst (raise k (Susp∙ (typ A))) (fst (suspMap n f) x)
        ≡ pt (Target k (Susp∙ (typ A))))
    step {A} k n f p x = raw x ∙ snd r
      where
      r : Susp∙ (typ A) →∙ Target k (Susp∙ (typ A))
      r = raise k (Susp∙ (typ A))
      raw : (u : S₊ (suc (suc n))) → fst r (fst (suspMap n f) u) ≡ fst r north
      raw north = refl
      raw south = refl
      raw (merid a i) t = undo (snd r)
        (cong (fst r) (merid (fst f a) ∙ sym (merid (pt A)))) (p a) t i

    six : (f : S₊∙ 10 →∙ S₊∙ 3) →
      ((x : S₊ 10) → fst ρ (fst f x) ≡ pt B) → stabilize ST.∣ f ∣₂ ≡ 1π' 16
    six f h = cong ST.∣_∣₂ (constantPointed≡ f₆ (funExt
      (step 0 14 f₅ (step 1 13 f₄ (step 2 12 f₃
        (step 3 11 f₂ (step 4 10 f₁ (step 5 9 f h))))))))
      where
      f₁ : S₊∙ 11 →∙ S₊∙ 4
      f₁ = suspMap 9 f
      f₂ : S₊∙ 12 →∙ S₊∙ 5
      f₂ = suspMap 10 f₁
      f₃ : S₊∙ 13 →∙ S₊∙ 6
      f₃ = suspMap 11 f₂
      f₄ : S₊∙ 14 →∙ S₊∙ 7
      f₄ = suspMap 12 f₃
      f₅ : S₊∙ 15 →∙ S₊∙ 8
      f₅ = suspMap 13 f₄
      f₆ : S₊∙ 16 →∙ S₊∙ 9
      f₆ = suspMap 14 f₅

  rep : (g : S₊ 9 → L) → S₊∙ 10 →∙ S₊∙ 3
  rep g = botᵣ {A = S₊∙ 2} 9 ((λ x → g x ∙ sym (g (ptSn 9))) , rCancel (g (ptSn 9)))

  lift-null : {Z : Pointed₀} (u : S₊∙ 3 →∙ Z) (g : S₊ 9 → L) →
    ((x : S₊ 9) → fst (Ω→ u) (g x) ≡ refl) →
    (x : S₊ 10) → fst u (fst (rep g) x) ≡ pt Z
  lift-null u g h x = pre x ∙ snd u
    where
    b = ptSn 9
    q : (y : S₊ 9) → cong (fst u) (g y) ≡ refl
    q y = undo (snd u) (cong (fst u) (g y)) (h y)
    pre : (z : S₊ 10) → fst u (fst (rep g) z) ≡ fst u north
    pre north = refl
    pre south = refl
    pre (merid a i) t = (cong-∙ (fst u) (g a) (sym (g b))
      ∙ cong₂ _∙_ (q a) (cong sym (q b)) ∙ sym (rUnit refl)) t i

abstract
  null : (g : S₊ 9 → L) → ((x : S₊ 9) → j (g x) ≡ refl) →
    stabilize (Sphere.value 8 g) ≡ 1π' 16
  null g h = six (rep g) (lift-null ρ g h)
