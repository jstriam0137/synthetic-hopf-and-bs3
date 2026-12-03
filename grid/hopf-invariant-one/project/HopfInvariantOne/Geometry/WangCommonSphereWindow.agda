{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.WangCommonSphereWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CubicFrobenius as Degree
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteDyadicHopfWindow as Hopf

private
  fits : (z : ℕ) → z ≤ suc (3 · z)
  fits z = suc (2 · z) , solveℕ!
  fits-target : (z : ℕ) → suc z ≤ suc (3 · z)
  fits-target z = 2 · z , solveℕ!
  slack : (z : ℕ) → z ≤ z + 64
  slack z = 64 , solveℕ!

module At (n j : ℕ) (degree : 2 + n ≡ Degree.twoPower j) where
  q = Degree.twoPower j
  D = suc (3 · q)
  base = D + 64
  N = 7 + base
  B = N + N
  extra = 5 · n + 145
  b = (2 + extra) + suc n
  sphere-degree : 8 + b ≡ B
  sphere-degree = open-degree ∙ cong (λ z → (7 + (suc (3 · z) + 64)) + (7 + (suc (3 · z) + 64))) degree
    where
    open-degree : 8 + b ≡ (7 + (suc (3 · (2 + n)) + 64)) + (7 + (suc (3 · (2 + n)) + 64))
    open-degree = solveℕ!
  covers : 2 + n ≤ D
  covers = subst (_≤ D) (sym degree) (fits q)
  covers-target : suc q ≤ D
  covers-target = fits-target q
  room : D ≤ suc b
  room = subst (λ z → suc (3 · z) ≤ suc b) degree (3 · n + 142 , solveℕ!)
  factor-room : D ≤ base
  factor-room = slack D
  module Factor = Sphere.Window.At base D factor-room 5 using (first; continuation; module I)
  module WithHopf (hs : HSpace (S₊∙ (suc n))) where
    open Hopf.At n j extra D hs degree covers room public using (Continuation; presentation)
    module On (tail : Continuation) = Hopf.At.Actual n j extra D hs degree covers room tail using (on-hⱼ)
