{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32OrdinaryTopOrder where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as F
import HopfInvariantOne.Geometry.Degree32ProjectiveIndependence as B
import HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate as C

private
  transfer : ∀ {X Y : Type₀} (e : X ≃ Y) (f : isFinSet X) →
    card (X , f) ≤ 4096 → card (Y , EquivPresIsFinSet e f) ≤ 4096
  transfer e (n , p) h = h
  e = coHom≅coHomRed 31 ℤ/2 (EM∙ ℤ/2 16) .fst
abstract
  spans : card (_ , F.single 15 32) ≤ 4096 → C.Low.Covers
  spans h = B.spans (EquivPresIsFinSet e (F.single 15 32)) (transfer e (F.single 15 32) h)
