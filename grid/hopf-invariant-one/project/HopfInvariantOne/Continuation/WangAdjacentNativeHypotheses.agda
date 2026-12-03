{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangAdjacentNativeHypotheses where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ; ≤-+ˡ; isProp≤)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorCoassociativity as Degree
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.WangWindowDegrees as Bounds
import HopfInvariantOne.Geometry.WangCommonSphereWindow as Window
import HopfInvariantOne.Geometry.WangCommonForwardValues as Values
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Geometry.FiniteDyadicValueDegreeIndependence as Actual
import HopfInvariantOne.Continuation.WangTargetInjection as Injection

module At (k n : ℕ) (degree : 2 + n ≡ CF.twoPower (5 + k)) (hs : HSpace (S₊∙ (suc n))) where
  private
    height = 5 + k
    module W = Window.At n height degree using (b; D; room; module WithHopf)
    module V = Values.At k n degree hs using (module On)
    module T = W.WithHopf hs using (Continuation)
    module Bound (r : ℕ) (p : r ≤ suc k) = Bounds.Step r height (≤-+ˡ {k = 4} p) using (source; target)
    inside : (r : ℕ) (p : r ≤ suc k) → CF.twoPower (4 + r) ≤ W.D
    inside r p = subst (_≤ W.D) (Degree.twoPower-agrees (4 + r)) (Bound.source r p)
  module On (tail : T.Continuation) (choice : V.On.Comparison tail) where
    private
      module M = Target.At W.b W.D W.room tail using (Target; from)
      module Z = Injection.At W.b W.D W.room tail using (injective)
      module C = V.On.From tail choice using (values)
      module A (r : ℕ) = Actual.At W.b W.D W.room (4 + r) tail using (value; independent; Target)
    abstract
      compute : (r : ℕ) (p : r ≤ suc k) (s : CF.twoPower (4 + r) ≤ W.D) (t : Wang.At.target-degree r ≤ W.D) →
        M.from choice r t .fst (A.value r s) ≡ C.values r p
      compute r p s t = cong (M.from choice r t .fst) (A.independent r s (inside r p))
        ∙ cong (λ z → M.from choice r z .fst (A.value r (inside r p))) (isProp≤ t (Bound.target r p))
    module Step (r : ℕ) (p : suc r ≤ suc k) where
      private left-bound = ≤-trans ≤-sucℕ p
      abstract
        predecessor : C.values r left-bound ≡ Wang.At.expected r →
          (s : CF.twoPower (4 + r) ≤ W.D) (t : Wang.At.target-degree r ≤ W.D) →
          M.from choice r t .fst (A.value r s) ≡ Wang.At.expected r
        predecessor prev s t = compute r left-bound s t ∙ prev
        successor : C.values (suc r) p ≡ AbGroupStr.0g (Wang.At.Target (suc r) .snd) →
          (s : CF.twoPower (5 + r) ≤ W.D) → A.value (suc r) s ≡ AbGroupStr.0g (A.Target (suc r) .snd)
        successor zero s = Z.injective choice (suc r) (Bound.target (suc r) p) (A.value (suc r) s)
          (compute (suc r) p s (Bound.target (suc r) p) ∙ zero)
