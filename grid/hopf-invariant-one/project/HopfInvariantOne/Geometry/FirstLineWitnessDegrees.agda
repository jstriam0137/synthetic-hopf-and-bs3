{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FirstLineWitnessDegrees where

-- The actual suspended H-space attachment gives a nonzero E₂ cycle in
-- every cohomologically complete second stage. The package is sealed
-- solely to prevent normalization of the entire Hopf construction when
-- checking the tower; the displayed equality names the original map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)

module Parameters (n r : ℕ) where
  k = (3 + r) + suc n
  p = r + (2 + 2 · n)
  A = S₊∙ (5 + p)
  X = S₊∙ (2 + k)
  above : 2 + k ≤ 5 + p
  above = suc n , solveℕ!
  bound : 2 + n ≤ 2 + k
  bound = (4 + r) , solveℕ!
  W = λ (f : A →∙ X) → Witness (cofib∙ (f .fst)) (2 + k) (2 + n) bound
  Data = Σ (A →∙ X) W

