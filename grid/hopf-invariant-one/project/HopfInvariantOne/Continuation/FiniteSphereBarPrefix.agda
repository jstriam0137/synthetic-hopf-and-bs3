{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FiniteSphereBarPrefix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.BarRowBoundIrrelevance as Bound
import HopfInvariantOne.Continuation.FiveLayerBarPullback as Pull

module At (b w : ℕ) (room : w ≤ suc b) (range : Grading.Cutoffs)
  (tower : Six.Window.SphereTower (suc b) w room) where
  private
    u = suc b
    module A = Six.Window.Selected u w room tower
    module R = Real.SixLayerRealization A.actual
    module E = Pull.Target R.earlyTower
    module T = H.At E.space E.arrow range w
    module Native = Rows.Window.On b w room range tower
    module C = Chain.Window u w room range
  open Native.Comparison public using (Comparison; comparison)
  a4 : w ≤ suc u
  a4 = ≤-trans room ≤-sucℕ
  module From (choice : Comparison) where
    module V = Native.Chosen choice
    private
      a3 = T.up a4
      a2 = T.up a3
      a1 = T.up a2
      a0 = T.up a1
      module L0 = C.Row (tower .fst)
      module L1 = C.Row (tower .snd .fst)
      module L2 = C.Row (tower .snd .snd .fst)
      module L3 = C.Row (tower .snd .snd .snd .fst)
      module L4 = C.Row (tower .snd .snd .snd .snd .fst)
      module M0 = Bound.At.With range 0 L1.k w (E.arrow 1) (E.arrow 0) L1.ample L0.ample V.v0 V.v1
      module M1 = Bound.At.With range 1 L2.k w (E.arrow 2) (E.arrow 1) L2.ample L1.ample V.v1 V.v2
      module M2 = Bound.At.With range 2 L3.k w (E.arrow 3) (E.arrow 2) L3.ample L2.ample V.v2 V.v3
      module M3 = Bound.At.With range 3 L4.k w (E.arrow 4) (E.arrow 3) L4.ample L3.ample V.v3 V.v4
    prefix : T.Lower 4 (suc u) a4 V.v4
    prefix = V.v3 , M3.change (T.up a4) (T.up a3) V.law3 ,
      V.v2 , M2.change (T.up a3) (T.up a2) V.law2 ,
      V.v1 , M1.change (T.up a2) (T.up a1) V.law1 ,
      V.v0 , M0.change (T.up a1) (T.up a0) V.law0 , tt
