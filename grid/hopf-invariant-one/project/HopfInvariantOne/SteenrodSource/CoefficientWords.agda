{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientWords where

open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.PowerArithmetic

-- Actual all-degree coefficients. Negative square indices and unstable
-- upper tails are governed by proved vanishing theorems, not fields.
C : (n : ℕ) → EM ℤ/2 n → (k : ℕ) → EM ℤ/2 k
C n x k = coefficient (double n) (coefficients n x) k

-- A two-operation word in a fixed output degree. For L=N+a+b this is
-- Sq^a Sq^b in coefficient-degree notation, with all transports explicit
-- only when compared to the conventional shifted square definition.
W : (N L b : ℕ) → EM ℤ/2 N → EM ℤ/2 L
W N L b x = C (N + b) (C N x (N + b)) L
