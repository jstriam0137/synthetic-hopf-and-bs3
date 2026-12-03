{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.WangSelectedForwardValues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Algebra.WangBigradedOperations as W
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Algebra.WangObservedValueAssembly as Assembly
import HopfInvariantOne.Algebra.WangBoundedValues as Bounded
import HopfInvariantOne.Geometry.FiniteDyadicValueDegreeIndependence as Actual
import HopfInvariantOne.Geometry.WangForwardValueAt as Point
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target

module Window (b w last : ℕ) (room : w ≤ suc b)
  (inside : (a : ℕ) → a ≤ last → P.twoPower (4 + a) ≤ w)
  (bounded : (a : ℕ) → a ≤ last → W.At.target-degree a ≤ w)
  (tail : Source.Window.Continuation b w room) where
  private
    module C = Target.At b w room tail using (from; module Bar)
  open C.Bar public using (Comparison; comparison)
  module From (choice : Comparison) where
    private module V (a : ℕ) (h : a ≤ last) = Point.Window.From b w room tail choice a (bounded a h) using (observe; value; computes)
    values : Bounded.At.Values last
    values a h = V.value a h (inside a h)
    module Last (ok : P.twoPower (4 + last) ≤ w) where
      private
        module D = Actual.At b w room (4 + last) tail using (Target; value)
        module A = Assembly.At last values using (Base; Products; steps; module On)
      open A public using (Base; Products; steps)
      observe : AbGroupHom D.Target (W.At.Target last)
      observe = V.observe last ≤-refl
      abstract
        computes : observe .fst (D.value ok) ≡ values last ≤-refl
        computes = V.computes last ≤-refl ok (inside last ≤-refl)
      open A.On D.Target (D.value ok) observe computes public using (reading)
