{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.NegativeCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import HopfInvariantOne.Geometry.CoefficientTrivialization
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.BasicLaws

open PlusBis

-- All coefficient degrees below the input degree vanish in the actual
-- total-square construction. These are precisely the negative Sq indices.
abstract
  coefficients-below-input : (n m : ℕ) (less : m < n) (bound : m ≤ n +' n)
    (a : EM ℤ/2 n)
    → projˣ (EM ℤ/2) (n +' n) m bound (coefficients n a) ≡ 0ₖ m
  coefficients-below-input n m (d , q) bound =
    MapsToTruncated.Nullhomotopy.homotopy n
      (EM∙ ℤ/2 n) (isConnectedEM n) (EM∙ ℤ/2 m) target-level
      ((λ a → projˣ (EM ℤ/2) (n +' n) m bound (coefficients n a))
        , cong (projˣ (EM ℤ/2) (n +' n) m bound) (coefficients-zero n)
          ∙ projection-zero (n +' n) m bound)
    where
    target-level : isOfHLevel (suc n) (EM ℤ/2 m)
    target-level = subst (λ k → isOfHLevel k (EM ℤ/2 m))
      (+-suc d (suc m) ∙ cong suc q) (isOfHLevelPlus d (hLevelEM ℤ/2 m))
