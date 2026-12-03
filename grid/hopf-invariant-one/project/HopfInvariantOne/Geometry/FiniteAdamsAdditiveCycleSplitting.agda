{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsAdditiveCycleSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
import HopfInvariantOne.Geometry.FiniteAdamsStageSplitting as Finite
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Closed
import HopfInvariantOne.Algebra.AdditiveFiniteCycleSplitting as Linear

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Stages.Window base w room
  module Row {h : ℕ} {X : Pointed₀} (x : T.Layer h X) (r : ℕ) (inside : r ≤ w) where
    private module A = T.Layer x
    module R = Closed.At.In A.obs (suc A.k) (suc A.k) (suc A.k) A.weak A.minimum A.minimum A.simple A.minimum
      (A.a + r) (A.stable r inside) (A.upper r inside)
  module Triple {h : ℕ} {X : Pointed₀} (tower : T.Tower (3 + h) X) (r : ℕ) (inside : r ≤ w) where
    private
      module Q = Exact.Window.Triple.In base w room {h = h} {X = X} tower r inside
      module D = Q.Q.D
      module A = Row.R (tower .snd .snd .fst) r inside
      module B = Row.R (tower .snd .fst) r inside
    module S = Linear.At D.First.differential D.Next.differential (Linear.coordinate-exponent A.B.Label A.read)
      (Finite.Window.At.finite base w room (tower .fst) r inside) B.B.Label B.B.enumeration B.read
    Splitting = S.Splitting
    choose : PT.∥ Splitting ∥₁
    choose = S.choose Q.kernel-to-image
