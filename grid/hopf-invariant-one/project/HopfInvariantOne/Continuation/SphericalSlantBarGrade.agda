{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SphericalSlantBarGrade where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite; substCommSlice)
open import Cubical.Data.Nat using (ℕ; isSetℕ)

-- A degree change on a spherical slant can be made before or after
-- applying the slant.  Only the identity types of natural numbers are sets here.
module At (H K : ℕ → Type₀) (degree : ℕ → ℕ) (read : (i : ℕ) → H (degree i) → K i) where
  abstract
    change : {raw i j : ℕ} (a : i ≡ j) (e : raw ≡ degree i) (f : raw ≡ degree j) (z : H raw) →
      read j (subst H f z) ≡ subst K a (read i (subst H e z))
    change {raw} {i} {j} a e f z = cong (read j)
      (cong (λ h → subst H h z) (isSetℕ raw (degree j) f (e ∙ cong degree a))
       ∙ substComposite H e (cong degree a) z)
      ∙ sym (substCommSlice (λ t → H (degree t)) K read a (subst H e z))
