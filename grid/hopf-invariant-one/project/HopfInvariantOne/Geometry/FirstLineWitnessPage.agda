{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FirstLineWitnessPage where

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
import HopfInvariantOne.Geometry.SquareDetectedPageClass as Page

open import HopfInvariantOne.Geometry.FirstLineWitnessDegrees using (module Parameters)

module Using (n r : ℕ) (z : Parameters.Data n r) where
    open Parameters n r
    module P = Page.At k p (suc n) above bound (z .fst)
    module InTower {B V W U : Pointed₀} (v : B →∙ P.F) (u₃ : V →∙ B) (u₄ : W →∙ V) (u₅ : U →∙ W)
      (kills : (x : coHom P.d ℤ/2 (typ P.F)) → coHomFun P.d (v .fst) x ≡ 0ₕ P.d) where
      module Q = P.Uniform v u₃ u₄ u₅ kills
      detected : PT.∥ Q.NonzeroCycle ∥₁
      detected = Q.theorem (z .snd)

