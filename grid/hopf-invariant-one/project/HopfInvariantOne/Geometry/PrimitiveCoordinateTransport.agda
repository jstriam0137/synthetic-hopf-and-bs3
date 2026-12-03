{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.PrimitiveCoordinateTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv; invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Primitive
import HopfInvariantOne.Geometry.AugmentedOperationDualComparison as Change

module At {X Y Z : Pointed₀} (s : X →∙ Y) (t : X →∙ Z) (u : Y →∙ Z) (N : ℕ)
  (commutes : (d : ℕ) (x : coHomRed d ℤ/2 Z) → coHomFun∙ d s (coHomFun∙ d u x) ≡ coHomFun∙ d t x)
  (equiv : (d : ℕ) → d ≤ 2 + N → isEquiv (coHomFun∙ {G = ℤ/2} d u)) where
  private
    module C = Change.At s t u N commutes equiv using (equivalence)
    module A = Primitive.On s N using (Forms)
    module B = Primitive.On t N using (Forms)
  abstract
    pull : B.Forms .fst → A.Forms .fst
    pull = invEq (C.equivalence .fst)
    reads : (φ : B.Forms .fst) (z : coHomRed (2 + N) ℤ/2 Z) → pull φ .fst .fst (coHomFun∙ (2 + N) u z) ≡ φ .fst .fst z
    reads φ z = cong (λ x → x .fst .fst z) (secEq (C.equivalence .fst) φ)
