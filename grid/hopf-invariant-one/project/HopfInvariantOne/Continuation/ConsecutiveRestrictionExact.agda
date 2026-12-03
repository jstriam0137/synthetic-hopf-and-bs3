{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.ConsecutiveRestrictionExact where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Diff
import HopfInvariantOne.Continuation.FirstMixedWindow as Window

-- At the intermediate layer, the outgoing differential is the quotient
-- followed by the older connecting map. Vanishing of the older restriction
-- makes its connecting map injective in this precise degree.
module At {W X Y Z : Pointed₀} (f : W →∙ X) (g : X →∙ Y) (h : Y →∙ Z) (d : ℕ) where
  private
    module A = Diff.Differential f g ℤ/2 d using (module Q; differential)
    module B = Diff.Differential g h ℤ/2 (suc d) using (module E; module L; differential)
  exact : Kills f d → Kills h (suc d) → (z : coHomRed (suc d) ℤ/2 A.Q.Cofiber) →
    isInKer B.differential z → isInIm A.differential z
  exact first last z ker = Window.Exact.from-kills f g d first z
    (B.L.connecting-injective-if-restriction-zero last (B.E.quotient-pullback .fst z) ker)
