{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.HSpaceFirstLineWitness where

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
import HopfInvariantOne.Geometry.HSpaceSuspendedDetection as Hopf

open import HopfInvariantOne.Geometry.FirstLineWitnessDegrees using (module Parameters)

module HopfMap (n : ℕ) (H : HSpace (S₊∙ (suc n))) (r : ℕ) where
  module S = Hopf.FromSphere n H
  module T = Parameters n r
  opaque
    chosen : T.Data
    chosen .fst = S.S.pointed (3 + r)
    chosen .snd = subst (λ { (d , b) → Witness (cofib∙ (S.S.pointed (3 + r) .fst)) d (2 + n) b })
      (Σ≡Prop (λ _ → isProp≤) (solveℕ!)) (S.nonzero-square (4 + r))
    attachment : chosen .fst ≡ S.S.pointed (3 + r)
    attachment = refl
