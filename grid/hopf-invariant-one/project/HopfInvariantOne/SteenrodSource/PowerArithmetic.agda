{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.PowerArithmetic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.EilenbergMacLane.Order2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.MasterTheorem
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (total-family)
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.CupArithmetic

open PlusBis

double : ℕ → ℕ
double n = n +' n

private
  shuffle : (n m : ℕ) → (n + n) + (m + m) ≡ (n + m) + (n + m)
  shuffle n m = sym (+-assoc n n (m + m))
    ∙ cong (n +_) (+-assoc n m m
      ∙ cong (_+ m) (+-comm n m)
      ∙ sym (+-assoc m n m))
    ∙ +-assoc n m (n + m)

cartan-degree : (n m : ℕ) → (double n +' double m) ≡ double (n +' m)
cartan-degree n m =
  +'≡+ (double n) (double m)
  ∙ cong₂ _+_ (+'≡+ n n) (+'≡+ m m)
  ∙ shuffle n m
  ∙ sym (cong₂ _+_ (+'≡+ n m) (+'≡+ n m))
  ∙ sym (+'≡+ (n +' m) (n +' m))

-- The original total family, with a proved source equation.
abstract
  power : (n : ℕ) → EM ℤ/2 n → EM ℤ/2 1 → EM ℤ/2 (double n)
  power = total-family

  power-source : (n : ℕ) (x : EM ℤ/2 n) (t : EM ℤ/2 1)
    → power n x t ≡ total-family n x t
  power-source n x t = refl

  coefficients-power : (n : ℕ) (x : EM ℤ/2 n) (t : EM ℤ/2 1)
    → decode (double n) (coefficients n x) t ≡ power n x t
  coefficients-power = coefficients-evaluate

  power-cartan : (n m : ℕ) (a : EM ℤ/2 n) (b : EM ℤ/2 m) (t : EM ℤ/2 1)
    → power (n +' m) (⌣ₖ₂ {n = n} {m = m} a b) t
      ≡ subst (EM ℤ/2) (cartan-degree n m)
          (⌣ₖ₂ {n = double n} {m = double m} (power n a t) (power m b t))
  power-cartan n m a b t =
    cong (subst (EM ℤ/2) pK) (S-Cartan X (λ _ → n) (λ _ → m) (λ _ → a) (λ _ → b))
    ∙ compSubstℕ {A = EM ℤ/2} pS pK (r ∙ cartan-degree n m)
    ∙ substComposite (EM ℤ/2) r (cartan-degree n m) _
    ∙ cong (subst (EM ℤ/2) (cartan-degree n m))
        (sym (substComp⌣ₖ N M (double n) pN (double m) pM r
          (S X (λ _ → n) (λ _ → a)) (S X (λ _ → m) (λ _ → b))))
    where
    X : RP∞' ℓ-zero
    X = EM₁-ℤ/2→RP∞' t
    N : ℕ
    N = ∑RP∞' X (λ _ → n)
    M : ℕ
    M = ∑RP∞' X (λ _ → m)
    pN : N ≡ double n
    pN = ∑RP∞'const X n
    pM : M ≡ double m
    pM = ∑RP∞'const X m
    pK : ∑RP∞' X (λ _ → n +' m) ≡ double (n +' m)
    pK = ∑RP∞'const X (n +' m)
    pS : N +' M ≡ ∑RP∞' X (λ _ → n +' m)
    pS = S-CartanPath X (λ _ → n) (λ _ → m)
    r : N +' M ≡ double n +' double m
    r = cong₂ _+'_ pN pM

abstract
  power-degree : {n m : ℕ} (p : n ≡ m) (x : EM ℤ/2 n) (t : EM ℤ/2 1)
    → subst (EM ℤ/2) (cong double p) (power n x t)
      ≡ power m (subst (EM ℤ/2) p x) t
  power-degree {n} = J
    (λ m p → (x : EM ℤ/2 n) (t : EM ℤ/2 1)
      → subst (EM ℤ/2) (cong double p) (power n x t)
        ≡ power m (subst (EM ℤ/2) p x) t)
    (λ x t → transportRefl (power n x t)
      ∙ cong (λ z → power n z t) (sym (transportRefl x)))

cartan-degree-plus : (n m : ℕ) → double n + double m ≡ double (n + m)
cartan-degree-plus n m = sym (+'≡+ (double n) (double m))
  ∙ cartan-degree n m ∙ cong double (+'≡+ n m)

abstract
  power-cartan-plus : (n m : ℕ) (a : EM ℤ/2 n) (b : EM ℤ/2 m) (t : EM ℤ/2 1)
    → power (n + m) (mul n m a b) t
      ≡ subst (EM ℤ/2) (cartan-degree-plus n m)
          (mul (double n) (double m) (power n a t) (power m b t))
  power-cartan-plus n m a b t =
    cong (λ z → power (n + m) z t) (mul-source n m a b)
    ∙ sym (power-degree (+'≡+ n m) (⌣ₖ₂ {n = n} {m = m} a b) t)
    ∙ cong (subst (EM ℤ/2) (cong double (+'≡+ n m))) (power-cartan n m a b t)
    ∙ compSubstℕ {A = EM ℤ/2} (cartan-degree n m) (cong double (+'≡+ n m))
        (+'≡+ (double n) (double m) ∙ cartan-degree-plus n m)
    ∙ substComposite (EM ℤ/2) (+'≡+ (double n) (double m)) (cartan-degree-plus n m) _
    ∙ cong (subst (EM ℤ/2) (cartan-degree-plus n m))
        (sym (mul-source (double n) (double m) (power n a t) (power m b t)))
