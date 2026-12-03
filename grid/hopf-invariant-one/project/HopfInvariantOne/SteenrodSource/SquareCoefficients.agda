{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.SquareCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.BasicLaws
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (total-family)
open import HopfInvariantOne.SteenrodSource.CoefficientHorner

open PlusBis

-- The original terms are large. These checked abstract equations expose
-- precisely their computation rules, without repeatedly unfolding the
-- projective Thom equivalence at small concrete degrees.
abstract
  coefficients : (n : ℕ) → EM ℤ/2 n → EM ℤ/2 ˣ (n +' n)
  coefficients = SqTot

  coefficients-source : (n : ℕ) (x : EM ℤ/2 n) → coefficients n x ≡ SqTot n x
  coefficients-source n x = refl

  coefficients-zero : (n : ℕ) → coefficients n (0ₖ n) ≡ EM-ℤ/2ˣ∙ (n +' n)
  coefficients-zero = SqTot-zero

  coefficients-top : (n : ℕ) (x : EM ℤ/2 n)
    → lastˣ (EM ℤ/2) (n +' n) (coefficients n x) ≡ ⌣ₖ₂ x x
  coefficients-top = total-top

  coefficients-square : (n i : ℕ) (p : i ≤ n) (x : EM ℤ/2 n)
    → Sq n i p x ≡ projˣ (EM ℤ/2) (n +' n) (i +' n) (SqIneq n i p) (coefficients n x)
  coefficients-square n i p x = refl

  coefficients-evaluate : (n : ℕ) (x : EM ℤ/2 n) (t : EM ℤ/2 1)
    → decode (n +' n) (coefficients n x) t ≡ total-family n x t
  coefficients-evaluate n x = decode-reconstruction (n +' n) (total-family n x)
