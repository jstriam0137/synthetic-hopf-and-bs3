{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TurnAdjunction where

-- A detector for an ordinary iterated suspension gives a detector
-- for the original map in the corresponding loop space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_; const∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; ΩSuspAdjointIso)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)

S : ℕ → Pointed₀
S n = S₊∙ (suc n)

Detected : (m n : ℕ) (f : typ (S m) → typ (S n)) (Y : Pointed₀) → Type₀
Detected m n f Y = Σ[ g ∈ (S n →∙ Y) ]
  (((x : typ (S m)) → fst g (f x) ≡ pt Y) → ⊥)

abstract
  pull : (m n : ℕ) (f : typ (S m) → typ (S n)) (Y : Pointed₀) →
    Detected (suc m) (suc n) (suspFun f) Y → Detected m n f (Ω Y)
  pull m n f Y (g , d) = k , λ h → d (lowered h)
    where
    i : Iso (S n →∙ Ω Y) (S (suc n) →∙ Y)
    i = ΩSuspAdjointIso {A = S n} {B = Y}
    k : S n →∙ Ω Y
    k = Iso.inv i g
    good : (u : typ (S (suc n))) → fst g u ≡ fst (Iso.fun i k) u
    good u = sym (cong (λ h → fst h u) (Iso.sec i g))
    lowered : ((x : typ (S m)) → fst k (f x) ≡ refl) →
      (x : typ (S (suc m))) → fst g (suspFun f x) ≡ pt Y
    lowered h x = good (suspFun f x) ∙ end x
      where
      end : (x : typ (S (suc m))) → fst (Iso.fun i k) (suspFun f x) ≡ pt Y
      end north = refl
      end south = refl
      end (merid a t) s = h a s t

  pointed : {A Y : Pointed₀} (f : A →∙ Y) →
    ((x : typ A) → fst f x ≡ pt Y) → f ≡ const∙ A Y
  pointed {A} {Y} f h i = (λ x → (h x ∙ correction) i) , λ j →
    hcomp (λ k → λ
      { (i = i0) → square (j ∨ k) j
      ; (i = i1) → pt Y
      ; (j = i0) → (h (pt A) ∙ correction) i
      ; (j = i1) → pt Y }) (square j (i ∨ j))
    where
    correction : pt Y ≡ pt Y
    correction = sym (h (pt A)) ∙ snd f
    square : h (pt A) ∙ correction ≡ snd f
    square = compPathl-cancel (h (pt A)) (snd f)
