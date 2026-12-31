{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PowerLoop where

-- Multiply the integral cohomology space by a positive integer.
-- Starting the recursion at one keeps the constant point strict.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base using (coHomK-ptd; coHomK)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; rUnitₖ; ∙≡+₂)
open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1; Kn→ΩKn+10ₖ; Kn→ΩKn+1-hom)
open import StemSeven.JamesPowers using (mulK)

module At (n : ℕ) where
  d = suc n
  X = coHomK-ptd d
  Y = coHomK-ptd (suc d)
  s : X ≃∙ Ω Y
  s = Kn≃ΩKn+1 , Kn→ΩKn+10ₖ d
  σ = ≃∙map s

  add = _+ₖ_ {n = suc d}
  times : ℕ → Y →∙ Y
  times zero = idfun∙ Y
  fst (times (suc k)) y = add y (fst (times k) y)
  snd (times (suc k)) = cong (_+ₖ_ {n = suc d} (pt Y)) (snd (times k))

  origin : (k : ℕ) → fst (times k) (pt Y) ≡ pt Y
  origin = λ k → snd (times k)

  abstract
    linear : (k : ℕ) (x : coHomK d) →
      fst σ (mulK (suc k) x) ≡ fst (Ω→ (times k)) (fst σ x)
    linear zero x = cong (fst σ) (rUnitₖ d x) ∙ doubleCompPath-filler refl (fst σ x) refl
    linear (suc k) x = Kn→ΩKn+1-hom d x (mulK (suc k) x)
      ∙ cong (fst σ x ∙_) (linear k x)
      ∙ ∙≡+₂ n (fst σ x) (fst (Ω→ (times k)) (fst σ x))
      ∙ pair
      where
      p : typ (Ω Y)
      p = fst σ x
      q : typ Y → typ Y
      q = fst (times k)
      r : q (pt Y) ≡ pt Y
      r = snd (times k)
      pair : cong₂ add p (fst (Ω→ (times k)) p) ≡ fst (Ω→ (times (suc k))) p
      pair i j = hcomp (λ l → λ
        { (i = i0) → add (p j) (doubleCompPath-filler (sym r) (cong q p) r l j)
        ; (i = i1) → doubleCompPath-filler (sym (snd (times (suc k))))
            (cong (fst (times (suc k))) p) (snd (times (suc k))) l j
        ; (j = i0) → add (pt Y) (r l)
        ; (j = i1) → add (pt Y) (r l) }) (add (p j) (q (p j)))
