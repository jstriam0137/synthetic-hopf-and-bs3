{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashKunnethFromBoundedBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Columns
import HopfInvariantOne.Geometry.ExternalCupRowShift as Shift
import HopfInvariantOne.Geometry.SmashPartialCupCoordinates as Partial

-- Only the bounded ordinary basis at width is used to control a
-- cohomology group in the larger degree lo+1+width.
module At (X Y : Pointed₀) (lo width : ℕ) (conn : isConnected (2 + lo) (typ X))
  (old : Columns.Columns (typ Y) width) where
  module D = Columns.Columns old
  module S = Shift.Window (typ Y) width D.count D.left D.right D.degree D.representatives
  private
    floor : (k : ℕ) → suc lo ≤ lo + suc k
    floor k = k , solveℕ!
    minimum : ∀ i → suc lo ≤ S.left lo i
    minimum i = floor (D.left i)
  module A = Partial.At X Y lo width D.count (S.left lo) D.right (S.grade lo) D.representatives minimum conn
  rows : A.C.RowsComplete
  rows j h = S.high lo j h (A.C.bound j h) (D.basis j h)
  comparison : ST.∥ A.Model ∥₂ ≃ coHomRed (lo + suc width) ℤ/2 (X ⋀∙ Y)
  comparison = A.From.comparison D.normalized rows
