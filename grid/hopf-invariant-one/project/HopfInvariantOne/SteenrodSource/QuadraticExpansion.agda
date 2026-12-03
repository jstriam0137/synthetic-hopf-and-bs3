{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.QuadraticExpansion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientTransport
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientFunctions
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.PowerPolynomial
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial

abstract
  quadratic-additive : (n : ℕ) (u : EM ℤ/2 1) (v w : EM ℤ/2 ˣ n)
    → quadratic-step n u (add-vector n v w)
      ≡ add-vector (2 + n) (quadratic-step n u v) (quadratic-step n u w)
  quadratic-additive n u v w = decode-injective (2 + n) _ _ λ t →
    decode-quadratic-step n u (add-vector n v w) t
    ∙ cong (mul 2 n (power 1 t u)) (decode-add-vector n v w t)
    ∙ mul-distrib-left 2 n (power 1 t u) (decode n v t) (decode n w t)
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 2 + n})
        (sym (decode-quadratic-step n u v t)) (sym (decode-quadratic-step n u w t))
    ∙ sym (decode-add-vector (2 + n) (quadratic-step n u v) (quadratic-step n u w) t)

  quadratic-iterate-additive : (r n : ℕ) (u : EM ℤ/2 1) (v w : EM ℤ/2 ˣ n)
    → quadratic-iterate r n u (add-vector n v w)
      ≡ add-vector (doubleℕ r + n) (quadratic-iterate r n u v) (quadratic-iterate r n u w)
  quadratic-iterate-additive zero n u v w = refl
  quadratic-iterate-additive (suc r) n u v w =
    cong (quadratic-step (doubleℕ r + n) u) (quadratic-iterate-additive r n u v w)
    ∙ quadratic-additive (doubleℕ r + n) u (quadratic-iterate r n u v) (quadratic-iterate r n u w)

  quadratic-respects-coefficients : (n m : ℕ) (u : EM ℤ/2 1) (v : EM ℤ/2 ˣ n) (w : EM ℤ/2 ˣ m)
    → ((k : ℕ) → coefficient n v k ≡ coefficient m w k)
    → (k : ℕ) → coefficient (2 + n) (quadratic-step n u v) k
      ≡ coefficient (2 + m) (quadratic-step m u w) k
  quadratic-respects-coefficients n m u v w p zero =
    quadratic-coefficient-zero n u v ∙ p 0 ∙ sym (quadratic-coefficient-zero m u w)
  quadratic-respects-coefficients n m u v w p (suc k) =
    quadratic-coefficient-suc n u v k
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = suc k}) (cong (mul 1 k u) (p k)) (p (suc k))
    ∙ sym (quadratic-coefficient-suc m u w k)

  quadratic-iterate-degree : (r : ℕ) {n m : ℕ} (p : n ≡ m) (u : EM ℤ/2 1) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient (doubleℕ r + m) (quadratic-iterate r m u (subst (EM ℤ/2 ˣ_) p v)) k
      ≡ coefficient (doubleℕ r + n) (quadratic-iterate r n u v) k
  quadratic-iterate-degree r {n} = J
    (λ m p → (u : EM ℤ/2 1) (v : EM ℤ/2 ˣ n) (k : ℕ)
      → coefficient (doubleℕ r + m) (quadratic-iterate r m u (subst (EM ℤ/2 ˣ_) p v)) k
        ≡ coefficient (doubleℕ r + n) (quadratic-iterate r n u v) k)
    (λ u v k → cong (λ z → coefficient (doubleℕ r + n) (quadratic-iterate r n u z) k) (transportRefl v))

  quadratic-iterate-front : (r n : ℕ) (u : EM ℤ/2 1) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient (doubleℕ r + (2 + n)) (quadratic-iterate r (2 + n) u (quadratic-step n u v)) k
      ≡ coefficient (doubleℕ (suc r) + n) (quadratic-iterate (suc r) n u v) k
  quadratic-iterate-front zero n u v k = refl
  quadratic-iterate-front (suc r) n u v k =
    quadratic-respects-coefficients (doubleℕ r + (2 + n)) (doubleℕ (suc r) + n) u
      (quadratic-iterate r (2 + n) u (quadratic-step n u v))
      (quadratic-iterate (suc r) n u v)
      (quadratic-iterate-front r n u v) k

-- A finite n+1-term fold: a node in degree j has exactly r powers of
-- the quadratic factor above it. This records every term without minus
-- arithmetic or an assumption that a coefficient has finite support.
expansion : (r n : ℕ) → EM ℤ/2 ˣ n → EM ℤ/2 1 → (k : ℕ) → EM ℤ/2 k
expansion r zero a u k = coefficient (doubleℕ r + 0)
  (quadratic-iterate r 0 u (constant-vector 0 (power 0 a u))) k
expansion r (suc n) (v , a) u k = expansion (suc r) n v u k
  +ₖ coefficient (doubleℕ r + double (suc n))
      (quadratic-iterate r (double (suc n)) u (constant-vector (double (suc n)) (power (suc n) a u))) k

abstract
  power-vector-expansion : (r n : ℕ) (v : EM ℤ/2 ˣ n) (u : EM ℤ/2 1) (k : ℕ)
    → coefficient (doubleℕ r + double n) (quadratic-iterate r (double n) u (power-vector n v u)) k
      ≡ expansion r n v u k
  power-vector-expansion r zero a u k = refl
  power-vector-expansion r (suc n) (v , a) u k =
    cong (λ w → coefficient (doubleℕ r + double (suc n)) w k)
      (quadratic-iterate-additive r (double (suc n)) u
        (subst (EM ℤ/2 ˣ_) (cartan-degree-plus 1 n) (quadratic-step (double n) u (power-vector n v u)))
        (constant-vector (double (suc n)) (power (suc n) a u)))
    ∙ coefficient-add (doubleℕ r + double (suc n)) _ _ k
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = k})
        (quadratic-iterate-degree r (cartan-degree-plus 1 n) u
          (quadratic-step (double n) u (power-vector n v u)) k
          ∙ quadratic-iterate-front r (double n) u (power-vector n v u) k
          ∙ power-vector-expansion (suc r) n v u k)
        refl

  extract-iterated-power : (n : ℕ) (a : EM ℤ/2 n) (u : EM ℤ/2 1) (k : ℕ)
    → extract (double (double n)) (λ t → power (double n) (power n a t) u) k
      ≡ expansion 0 (double n) (coefficients n a) u k
  extract-iterated-power n a u k = extract-evaluation (double (double n)) _
    (power-vector (double n) (coefficients n a) u) (decode-iterated-coefficients n a u) k
    ∙ power-vector-expansion 0 (double n) (coefficients n a) u k
