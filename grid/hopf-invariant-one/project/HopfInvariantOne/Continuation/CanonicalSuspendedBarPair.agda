{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalSuspendedBarPair where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Continuation.SphereAxisBarRows as Suspended
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.RightAxisTower as Axis

module At (b c w : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    P = 8 + b
    u = suc b + (7 + suc c)
    k = 4 + u
    module F = Canonical.Factor.On (suc b) w fits s
    module G = Canonical.Factor.On (suc c) w fits′ t
    module R = Tower.Window.At (suc c) w fits′ 5
    tower : Six.Window.SphereTower (suc c) w fits′
    tower = R.first , t
    module T = Rows.Window.On c w fits′ range tower
    module C = Chain.Window (suc c) w fits′ range
    module A = Axis.At F.X G.X F.step G.step 0 0
    module M = H.At A.X A.axis range w
  grade : (r : ℕ) → P + (6 + (suc c + r)) ≡ 6 + (u + r)
  grade r = solveℕ!
  module From (choice : T.Comparison.Comparison) (a : w ≤ k) where
    private
      module V = T.Chosen choice
    module Suspension = Suspended.At.Pair (5 + b) (Sphere.Top.generator P) (G.step 1) (G.step 0)
      range 0 (3 + suc c) (suc k) w (C.Row.ample (t .fst)) (C.Row.ample R.first) (M.up a) (M.up (M.up a)) grade V.v1 V.v0
    v₀ : M.Row 0 (suc k) (M.up a)
    v₀ = Suspension.Prev.values
    v₁ : M.Row 1 k a
    v₁ = Suspension.Next.values
    law : M.Law 0 k a v₀ v₁
    law = Suspension.law V.law0
