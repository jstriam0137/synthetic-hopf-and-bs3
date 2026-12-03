{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteDyadicValueDegreeIndependence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as S
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Comparison.Homology as H

module At (b w : ℕ) (room : w ≤ suc b) (j : ℕ) (tail : S.Window.Continuation b w room) where
  private
    module B = Sphere.Window.At (suc b) w room 5 using (first)
    module A = Six.Window.Selected (suc b) w room (B.first , tail) using (actual)
    module T = Real.SixLayerRealization A.actual using (earlyTower)
    module Q = Shift.Window T.earlyTower (2 + (b + P.twoPower j)) using (target; geometric-d₂)
    module L (p : P.twoPower j ≤ w) = S.Window.In.Actual b w room j p tail using (generator)
  Target : AbGroup ℓ-zero
  Target = H.Construction.Homology Q.target
  value : P.twoPower j ≤ w → Target .fst
  value p = Q.geometric-d₂ .fst (L.generator p)
  independent : (p q : P.twoPower j ≤ w) → value p ≡ value q
  independent p q = cong value (isProp≤ p q)
