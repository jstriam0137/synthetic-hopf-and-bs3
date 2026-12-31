{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FirstWordRange where

-- Write p = 3 + q and s = 1 + t. For s ≤ 4p − 8, the word
-- comparison at every odd sphere S^(3+2r) only needs factors
-- 2 through p−1. This gives a lifting square for the actual
-- iterated suspension, without a separate calculation for each p.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; isEvenT)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤-refl; ≤-sucℕ; ≤SumLeft; ≤-·ʳ;
  ≤-+ˡ; <-·-cancelˡ; pred-≤-pred)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Unit using (tt; tt*)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import StemSeven.TorsionTransfer using (Inverse)
open import MultipleLift using (Divides; module By)
open import OddWordRange using (Factors)
import OddWordRange
import SuspensionDivision
import DoubleUnit

Units : ℕ → Type₁
Units q = (k : ℕ) → k < suc q → Inverse (3 + q) (2 + k)

private
  even : (r : ℕ) → isEvenT (4 + r · 2)
  even zero = tt
  even (suc r) = even r

  abstract
    factors : (q : ℕ) → Units q → (j : ℕ) → j ≤ suc q → Factors (3 + q) j
    factors q u zero h = tt*
    factors q u (suc j) h = u j h , factors q u j (≤-trans ≤-sucℕ h)

    cutoff : (q t g : ℕ) → 5 + t ≤ (4 + g) · (2 + q) → quotient (4 + t) / (4 + g) ≤ suc q
    cutoff q t g h = pred-≤-pred (<-·-cancelˡ {k = 3 + g} {m = j} {n = 2 + q}
      (≤-trans (≤-+ˡ {k = 1} low) h))
      where
      j : ℕ
      j = quotient (4 + t) / (4 + g)
      low : (4 + g) · j ≤ 4 + t
      low = (4 + t) mod (4 + g) , ≡remainder+quotient (4 + g) (4 + t)

module Layer (q : ℕ) (u : Units q) (t : ℕ) where
  p = 3 + q
  module D = SuspensionDivision.At p (2 + t) 2

  private
    Face : ℕ → ℕ → Type₀
    Face n m = Divides p (DoubleUnit.On.At.E (S₊∙ (suc m)) (suc n))

  abstract
    step : (r : ℕ) → 5 + t ≤ (4 + r · 2) · (2 + q) → Divides p (D.E² r)
    step r h = subst2 {x = 2 + (t + r · 2)} {y = r · 2 + (2 + t)}
      {z = 2 + r · 2} {w = r · 2 + 2} Face solveℕ! solveℕ!
      (OddWordRange.At.divides t (r · 2) p (even r)
        (factors q u _ (cutoff q t (r · 2) h)))

module Wide (q : ℕ) (u : Units q) (t : ℕ) (h : 5 + t ≤ 4 · (2 + q)) where
  open Layer q u t public using (p; module D)

  abstract
    step : (r : ℕ) → Divides p (D.E² r)
    step r = Layer.step q u t r (≤-trans h (≤-·ʳ {m = 4} {n = 4 + r · 2} {k = 2 + q} ≤SumLeft))

    transfer : (r : ℕ) → D.Test r
    transfer zero = By.equivalence p (idGroupEquiv {G = D.G zero})
    transfer (suc r) = D.step r (transfer r) (step r)

abstract
  first-range : (q t : ℕ) → t ≤ 2 + q · 2 → 5 + t ≤ 4 · (2 + q)
  first-range q t h = ≤-trans (≤-+ˡ {k = 5} h) (suc (q · 2) , solveℕ!)

module At (q : ℕ) (u : Units q) (t : ℕ) (h : t ≤ 2 + q · 2) = Wide q u t (first-range q t h)
