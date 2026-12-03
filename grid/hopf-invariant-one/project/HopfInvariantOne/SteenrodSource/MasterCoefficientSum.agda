{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.MasterCoefficientSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientFunctions
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.PowerMaster
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.SecondCoefficient
open import HopfInvariantOne.SteenrodSource.BivariateCoefficients
import HopfInvariantOne.SteenrodSource.CoefficientFold as Fold

module InDegree (k l : ℕ) where
  module F = Fold.Construction (EM ℤ/2 l) (_+ₖ_ {G = ℤ/2} {n = l})
    (λ r n a → second-term r n a k l)

  abstract
    second-expansion-as-fold : (r n : ℕ) (v : EM ℤ/2 ˣ n)
      → second-expansion r n v k l ≡ F.fold r n v
    second-expansion-as-fold r zero a = refl
    second-expansion-as-fold r (suc n) (v , a) =
      cong (_+ₖ second-term r (suc n) a k l) (second-expansion-as-fold (suc r) n v)

    second-expansion-sum : (r n : ℕ) (v : EM ℤ/2 ˣ n)
      → second-expansion r n v k l
        ≡ sum≤ n (λ j p → second-term (r + fst p) j (coefficient n v j) k l) (_+ₖ_ {G = ℤ/2} {n = l})
    second-expansion-sum r n v = second-expansion-as-fold r n v ∙ F.fold-coefficient-sum r n v

coefficient-sum : (n : ℕ) → EM ℤ/2 n → (k l : ℕ) → EM ℤ/2 l
coefficient-sum n a k l = sum≤ (double n)
  (λ j p → second-term (fst p) j (coefficient (double n) (coefficients n a) j) k l)
  (_+ₖ_ {G = ℤ/2} {n = l})

abstract
  iterated-power-sum : (n : ℕ) (a : EM ℤ/2 n) (k l : ℕ)
    → extract k (λ u → extract (double (double n)) (λ t → power (double n) (power n a t) u) k) l
      ≡ coefficient-sum n a k l
  iterated-power-sum n a k l = iterated-power-double-coefficient n a k l
    ∙ InDegree.second-expansion-sum k l 0 (double n) (coefficients n a)

  -- A literal finite binomial sum identity obtained from the actual
  -- master theorem. Its arguments r and s are the two monomial exponents;
  -- l is the common cohomological coefficient degree. Bounds are carried
  -- by the source sum, and second-term includes the exact zero-tail test.
  master-coefficient-sum : (n : ℕ) (a : EM ℤ/2 n) (r s l : ℕ)
    → r + (s + l) ≡ double (double n)
    → coefficient-sum n a (s + l) l ≡ coefficient-sum n a (r + l) l
  master-coefficient-sum n a r s l p =
    sym (iterated-power-sum n a (s + l) l)
    ∙ cong (λ g → extract (s + l) g l) (funExt λ u →
        sym (extract-degree (sym p) (λ t → power (double n) (power n a t) u) (s + l)))
    ∙ extract-interchange r s l f
    ∙ cong (λ g → extract (r + l) g l) (funExt λ t →
        cong (λ h → extract (r + (s + l)) h (r + l))
          (funExt λ u → cong (subst (EM ℤ/2) (sym p)) (power-master n a t u))
        ∙ extract-degree (sym p) (λ u → power (double n) (power n a u) t) (r + l))
    ∙ iterated-power-sum n a (r + l) l
    where
    f : (t u : EM ℤ/2 1) → EM ℤ/2 (r + (s + l))
    f t u = subst (EM ℤ/2) (sym p) (power (double n) (power n a t) u)
