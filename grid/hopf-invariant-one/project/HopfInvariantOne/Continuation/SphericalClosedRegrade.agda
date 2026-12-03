{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SphericalClosedRegrade where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; injSuc; isSetℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Continuation.NativeLeftCocycleTest as Test
import HopfInvariantOne.Continuation.FourthDegreePredicate as Grade

module At (T : TowerSix ℓ-zero) where
  private
    H : ℕ → Type₀
    H k = coHomRed k ℤ/2 (PointedArrow.Cofiber (TowerSix.i₃ T))
    Closed = Test.Window.Test.SphericallyClosed T
  abstract
    preserves : {n k : ℕ} (e : 4 + n ≡ 4 + k) (v : H (4 + n)) →
      Closed n v → Closed k (subst H e v)
    preserves {n} {k} = Grade.At.change H Closed {n} {k}
