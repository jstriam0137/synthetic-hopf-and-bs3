{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.SecondCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Bool.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientShifts
open import HopfInvariantOne.SteenrodSource.CoefficientFunctions
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.PowerPolynomial
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial
open import HopfInvariantOne.SteenrodSource.QuadraticExpansion

abstract
  extract-scale : (n : ℕ) (b : Bool) (f : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ)
    → extract n (λ t → scaleₖ n b (f t)) k ≡ scaleₖ k b (extract n f k)
  extract-scale n false f k = extract-zero n k
  extract-scale n true f k = refl

  extract-linear-power : (r n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ)
    → extract (r + n) (λ t → linear-power r n t (f t)) k ≡ extract n f k
  extract-linear-power zero n f k = refl
  extract-linear-power (suc r) n f k = extract-variable (r + n) (λ t → linear-power r n t (f t)) k
    ∙ extract-linear-power r n f k

  extract-power : (n : ℕ) (a : EM ℤ/2 n) (k : ℕ)
    → extract (double n) (power n a) k ≡ coefficient (double n) (coefficients n a) k
  extract-power n a = extract-evaluation (double n) (power n a) (coefficients n a) (coefficients-power n a)

  extract-quadratic-monomial-below : (r n k l : ℕ) (a : EM ℤ/2 n) → k < double n
    → extract k (λ u → coefficient (doubleℕ r + double n)
        (quadratic-iterate r (double n) u (constant-vector (double n) (power n a u))) k) l
      ≡ 0ₖ l
  extract-quadratic-monomial-below r n k l a p =
    cong (λ f → extract k f l) (funExt λ u → quadratic-monomial-below r (double n) u (power n a u) k p)
    ∙ extract-zero k l

  extract-quadratic-monomial : (r n s l : ℕ) (a : EM ℤ/2 n)
    → extract (s + double n) (λ u → coefficient (doubleℕ r + double n)
        (quadratic-iterate r (double n) u (constant-vector (double n) (power n a u))) (s + double n)) l
      ≡ scaleₖ l (choose₂ r s) (coefficient (double n) (coefficients n a) l)
  extract-quadratic-monomial r n s l a =
    cong (λ f → extract (s + double n) f l)
      (funExt λ u → quadratic-monomial-coefficient r (double n) s u (power n a u))
    ∙ extract-scale (s + double n) (choose₂ r s) (λ u → linear-power s (double n) u (power n a u)) l
    ∙ cong (scaleₖ l (choose₂ r s)) (extract-linear-power s (double n) (power n a) l ∙ extract-power n a l)

  extract-quadratic-monomial-index : (r n s k l : ℕ) (q : s + double n ≡ k) (a : EM ℤ/2 n)
    → extract k (λ u → coefficient (doubleℕ r + double n)
        (quadratic-iterate r (double n) u (constant-vector (double n) (power n a u))) k) l
      ≡ scaleₖ l (choose₂ r s) (coefficient (double n) (coefficients n a) l)
  extract-quadratic-monomial-index r n s k l q a =
    cong (λ f → extract k f l) (funExt λ u → coefficient-index (doubleℕ r + double n)
      (quadratic-iterate r (double n) u (constant-vector (double n) (power n a u))) q)
    ∙ extract-degree q (λ u → coefficient (doubleℕ r + double n)
        (quadratic-iterate r (double n) u (constant-vector (double n) (power n a u))) (s + double n)) l
    ∙ extract-quadratic-monomial r n s l a

-- The exact term of the double coefficient extraction. The only case
-- distinction is the necessary nonnegative exponent condition 2n≤k.
second-term : (r n : ℕ) → EM ℤ/2 n → (k l : ℕ) → EM ℤ/2 l
second-term r n a k l with Dichotomyℕ (double n) k
... | inl (s , q) = scaleₖ l (choose₂ r s) (coefficient (double n) (coefficients n a) l)
... | inr p = 0ₖ l

abstract
  extract-quadratic-term : (r n : ℕ) (a : EM ℤ/2 n) (k l : ℕ)
    → extract k (λ u → coefficient (doubleℕ r + double n)
        (quadratic-iterate r (double n) u (constant-vector (double n) (power n a u))) k) l
      ≡ second-term r n a k l
  extract-quadratic-term r n a k l with Dichotomyℕ (double n) k
  ... | inl (s , q) = extract-quadratic-monomial-index r n s k l q a
  ... | inr p = extract-quadratic-monomial-below r n k l a p

second-expansion : (r n : ℕ) → EM ℤ/2 ˣ n → (k l : ℕ) → EM ℤ/2 l
second-expansion r zero a k l = second-term r 0 a k l
second-expansion r (suc n) (v , a) k l = second-expansion (suc r) n v k l +ₖ second-term r (suc n) a k l

abstract
  extract-expansion : (r n : ℕ) (v : EM ℤ/2 ˣ n) (k l : ℕ)
    → extract k (λ u → expansion r n v u k) l ≡ second-expansion r n v k l
  extract-expansion r zero a k l = extract-quadratic-term r 0 a k l
  extract-expansion r (suc n) (v , a) k l =
    extract-add k (λ u → expansion (suc r) n v u k)
      (λ u → coefficient (doubleℕ r + double (suc n))
        (quadratic-iterate r (double (suc n)) u (constant-vector (double (suc n)) (power (suc n) a u))) k) l
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = l}) (extract-expansion (suc r) n v k l)
        (extract-quadratic-term r (suc n) a k l)

  -- A fully evaluated finite binomial formula for both universal
  -- coefficients of the actual iterated total power. Reindexing this
  -- explicit n+1-node fold into the conventional Adem sums is separate.
  iterated-power-double-coefficient : (n : ℕ) (a : EM ℤ/2 n) (k l : ℕ)
    → extract k (λ u → extract (double (double n)) (λ t → power (double n) (power n a t) u) k) l
      ≡ second-expansion 0 (double n) (coefficients n a) k l
  iterated-power-double-coefficient n a k l =
    cong (λ f → extract k f l) (funExt λ u → extract-iterated-power n a u k)
    ∙ extract-expansion 0 (double n) (coefficients n a) k l
