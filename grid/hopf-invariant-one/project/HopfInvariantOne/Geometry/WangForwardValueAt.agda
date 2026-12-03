{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.WangForwardValueAt where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.CubicFrobenius as Degree
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.FiniteDyadicValueDegreeIndependence as Actual
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Forward

module Window (b w : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private module F = Forward.At b w room tail using (module Bar; from)
  module From (choice : F.Bar.Comparison) (a : ℕ) (within : Wang.At.target-degree a ≤ w) where
    private module R = Actual.At b w room (4 + a) tail using (Target; value; independent)
    observe : AbGroupHom R.Target (Wang.At.Target a)
    observe = F.from choice a within
    value : Degree.twoPower (4 + a) ≤ w → Wang.At.Target a .fst
    value p = observe .fst (R.value p)
    abstract
      computes : (p q : Degree.twoPower (4 + a) ≤ w) → observe .fst (R.value p) ≡ value q
      computes p q = cong (observe .fst) (R.independent p q)
