{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SteenrodMilnorProjectivePowers where

-- All coefficients Sq^i(u^n)=binom(n,i) u^(n+i) for the actual
-- degree-one projective-space generator. This is the Cartan input
-- for the functional on composite Steenrod operations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool.Base using (Bool; true; _and_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.SteenrodSource.CartanSquares using (cartan-summand-degree)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right)
import HopfInvariantOne.Algebra.MilnorProjectivePascal as P
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as Scalar
open Scalar using (module C; gen; bit; add; cup; reindex)

private
  Sq = C.SqH⁺

  zero-index : (n : ℕ) → Sq n 0 (gen n) ≡ bit (n + 0) (choose₂ n 0)
  zero-index n = sym (subst⁻Subst C.H p (Sq n 0 (gen n))) ∙ cong (subst C.H (sym p)) (C.SqH⁺-identity n (gen n))
    ∙ reindex (sym p) true ∙ cong (bit (n + 0)) (sym (choose₂-zero-right n))
    where p = N.+-zero n

  one : (i : ℕ) → Sq 1 i (gen 1) ≡ bit (1 + i) (choose₂ 1 i)
  one zero = zero-index 1
  one 1 = C.SqH⁺-top 1 (gen 1) ∙ cup 1 1 true true
  one (suc (suc i)) = C.SqH⁺-above 1 (2 + i) (suc-≤-suc (suc-≤-suc zero-≤)) (gen 1)

  sum-coordinates : (d count : ℕ) (terms : ℕ → C.H d) (bits : ℕ → Bool)
    → ((j : ℕ) → j < count → terms j ≡ bit d (bits j)) → C.sumH d count terms ≡ bit d (P.sum count bits)
  sum-coordinates d zero terms bits equal = refl
  sum-coordinates d (suc count) terms bits equal = cong₂ (Scalar.H._+_ d) (equal count ≤-refl)
    (sum-coordinates d count terms bits (λ j smaller → equal j (<≤-trans smaller ≤-sucℕ)))
    ∙ add d (bits count) (P.sum count bits)

  module Next (n : ℕ) (previous : (i : ℕ) → Sq n i (gen n) ≡ bit (n + i) (choose₂ n i)) where
    terms = λ (i : ℕ) → C.cartan-class-term 1 n i (gen 1) (gen n)
    coefficient : (i j : ℕ) → j ≤ i → terms i j ≡ bit ((1 + n) + i) (P.row n i j)
    coefficient i j le = C.cartan-class-term-below 1 n i (gen 1) (gen n) j le
      ∙ cong (subst C.H p) (cong₂ (C.cupH⁺ (1 + (i ∸ j)) (n + j)) (one (i ∸ j)) (previous j)
        ∙ cup (1 + (i ∸ j)) (n + j) (choose₂ 1 (i ∸ j)) (choose₂ n j))
      ∙ reindex p (P.row n i j)
      where p = cartan-summand-degree 1 n i j le

    step : (i : ℕ) → Sq (suc n) i (gen (suc n)) ≡ bit (suc n + i) (choose₂ (suc n) i)
    step i = cong (Sq (suc n) i) (sym (cup 1 n true true)) ∙ C.SqH⁺-Cartan 1 n i (gen 1) (gen n)
      ∙ sum-coordinates (suc n + i) (suc i) (terms i) (P.row n i) (λ j h → coefficient i j (pred-≤-pred h))
      ∙ cong (bit (suc n + i)) (P.formula n i)

square-on-power : (n i : ℕ) → C.SqH⁺ n i (gen n) ≡ bit (n + i) (choose₂ n i)
square-on-power zero zero = zero-index 0
square-on-power zero (suc i) = C.SqH⁺-above 0 (suc i) zero-<suc (gen 0)
square-on-power (suc n) i = Next.step n (square-on-power n) i
