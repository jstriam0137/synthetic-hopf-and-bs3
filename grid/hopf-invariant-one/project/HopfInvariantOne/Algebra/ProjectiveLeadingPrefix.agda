{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveLeadingPrefix where

-- If the nonunit exponents use budget b, and there are e+f unit
-- exponents left, the square of degree b+e increments all nonunits and
-- exactly the first e units. Its new nonunit budget is twice b+e.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Vec.Base using ([]; _∷_; replicate)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep

data Profile : ∀ {n} → Heights n → ℕ → ℕ → Type₀ where
  units : (f : ℕ) → Profile (replicate {n = f} 0) f 0
  nonunit : ∀ {n free b} {xs : Heights n} h → Profile xs free b →
    Profile (suc h ∷ xs) free (twoPower (suc h) + b)

record Extension {n : ℕ} (xs : Heights n) (a free : ℕ) : Type₀ where
  field
    choice : Choices n
    prefix : Prefix xs choice
    square-degree : cost xs choice ≡ a
    profile : Profile (apply xs choice) free (a + a)
open Extension

private
  keep-zero : (n : ℕ) → apply (replicate {n = n} 0) (replicate false) ≡ replicate 0
  keep-zero zero = refl
  keep-zero (suc n) = cong (0 ∷_) (keep-zero n)
  zero-cost : (n : ℕ) → cost (replicate {n = n} 0) (replicate false) ≡ 0
  zero-cost zero = refl
  zero-cost (suc n) = zero-cost n
  twice : ∀ p a → (p + p) + (a + a) ≡ (p + a) + (p + a)
  twice p a = solveℕ!
  prepend : ∀ {n a free} {xs : Heights n} (h : ℕ) → Extension xs a free →
    Extension (h ∷ xs) (twoPower h + a) free
  choice (prepend h t) = true ∷ choice t
  prefix (prepend h t) = take (prefix t)
  square-degree (prepend h t) = cong (twoPower h +_) (square-degree t)
  profile (prepend {a = a} {free} h t) = subst (Profile _ free) (twice (twoPower h) a) (nonunit h (profile t))
  initial : (e f : ℕ) → Extension (replicate {n = e + f} 0) e f
  choice (initial zero f) = replicate false
  prefix (initial zero f) = stop
  square-degree (initial zero f) = zero-cost f
  profile (initial zero f) = subst (λ v → Profile v f 0) (sym (keep-zero f)) (units f)
  initial (suc e) f = prepend 0 (initial e f)

extend : ∀ {n z b} {xs : Heights n} → Profile xs z b → (e f : ℕ) → z ≡ e + f → Extension xs (b + e) f
extend (units z) e f p = subst (λ n → Extension (replicate {n = n} 0) e f) (sym p) (initial e f)
extend (nonunit {b = b} {xs = xs} h t) e f p =
  subst (λ a → Extension (suc h ∷ xs) a f) (+-assoc (twoPower (suc h)) b e) (prepend (suc h) (extend t e f p))
