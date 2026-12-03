{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.Normalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2 using (⌣ₖ₂)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base using (Sq)
open import HopfInvariantOne.SteenrodSource.BasicLaws
open import HopfInvariantOne.SteenrodSource.ZerothOne
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.LinearCartan
open import HopfInvariantOne.Geometry.CircleCupEquivalence

abstract
  square-in-degree-zero : (a : EM ℤ/2 0) → ⌣ₖ₂ {n = 0} {m = 0} a a ≡ a
  square-in-degree-zero = ℤ/2-elim refl refl

  -- Normalization of the original source-defined squares, with no law
  -- interface as input. The induction is detected by actual circle cups.
  Sq-normalization : (n : ℕ) (p : 0 ≤ n) (x : EM ℤ/2 n) → Sq n 0 p x ≡ x
  Sq-normalization zero p x = Sq-top 0 p x ∙ square-in-degree-zero x
  Sq-normalization (suc zero) p x = Sq-zero-degree-one p x
  Sq-normalization (suc (suc n)) p x =
    cong (λ h → h .fst x)
      (cup-circle-detects-EM-functions n
        (Sq (2 + n) 0 p , Sq-zero (2 + n) 0 p)
        (idfun (EM ℤ/2 (2 + n)) , refl)
        (λ a s → Sq-zero-linear (suc n) p zero-≤ (circle-generator .fst s) a
            (circle-generator-square-zero s)
          ∙ cong (mul 1 (suc n) (circle-generator .fst s))
              (Sq-normalization (suc n) zero-≤ a)))

  SqH-normalization : ∀ {ℓ} {A : Type ℓ} (n : ℕ) (p : 0 ≤ n) (u : coHom n ℤ/2 A)
    → SqH n 0 p u ≡ u
  SqH-normalization {A = A} n p = ST.elim (λ _ → isSetPathImplicit)
    (λ (f : A → EM ℤ/2 n) → cong ∣_∣₂ (funExt λ x → Sq-normalization n p (f x)))
