{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedNativeSpherePrefix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MilnorBigraded as N
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Continuation.FiveLayerBarPullback as Pull
import HopfInvariantOne.Continuation.ShiftedBarHomotopy as Shifted
import HopfInvariantOne.Continuation.CappedNativeBarRow as Cap
import HopfInvariantOne.Continuation.CappedNativeBarHead as Head
import HopfInvariantOne.Continuation.CappedNativeBarChainLaw as Law

module At (b k j w : ℕ) (split : k + j ≡ b) (room : w ≤ suc b) (fits : w ≤ k)
  (range : G.Cutoffs) (tower : Six.Window.SphereTower (suc b) w room)
  (β : N.N j 1 .fst) (closed : N.d j 1 .fst β ≡ AbGroupStr.0g (N.N j 2 .snd)) where
  private
    u = suc b
    module S = Six.Window.Selected u w room tower
    module R = Real.SixLayerRealization S.actual
    module E = Pull.Target R.earlyTower
    module T = Shifted.At E.space E.arrow range w 1
    module Native = Rows.Window.On b w room range tower
    module C = Chain.Window u w room range
    module L0 = C.Row (tower .fst)
    module L1 = C.Row (tower .snd .fst)
    module L2 = C.Row (tower .snd .snd .fst)
    module L3 = C.Row (tower .snd .snd .snd .fst)
    Z : ℕ → Pointed₀
    Z n = PointedArrow.Cofiber (E.arrow n)
    k3 = 4 + k
    k2 = suc k3
    k1 = suc k2
    k0 = suc k1
    s3 : k3 + j ≡ L3.k
    s3 = cong (4 +_) split
    s2 : k2 + j ≡ L2.k
    s2 = cong suc s3
    s1 : k1 + j ≡ L1.k
    s1 = cong suc s2
    s0 : k0 + j ≡ L0.k
    s0 = cong suc s1
  ample : w ≤ 3 + k
  ample = ≤-trans fits (≤SumRight {n = k} {k = 3})
  private
    a3 : w ≤ k3
    a3 = T.up {k = 3 + k} ample
    a2 : w ≤ k2
    a2 = T.up a3
    a1 : w ≤ k1
    a1 = T.up a2
    a0 : w ≤ k0
    a0 = T.up a1
    module R3 = Cap.At range j β 3 k3 L3.k w s3 a3 L3.ample (Z 3)
    module R2 = Cap.At range j β 2 k2 L2.k w s2 a2 L2.ample (Z 2)
    module R1 = Cap.At range j β 1 k1 L1.k w s1 a1 L1.ample (Z 1)
    module R0 = Cap.At range j β 0 k0 L0.k w s0 a0 L0.ample (Z 0)
    module D2 = Law.At range j β closed 2 k3 L3.k w s3 a3 L3.ample a2 L2.ample (E.arrow 3) (E.arrow 2)
    module D1 = Law.At range j β closed 1 k2 L2.k w s2 a2 L2.ample a1 L1.ample (E.arrow 2) (E.arrow 1)
    module D0 = Law.At range j β closed 0 k1 L1.k w s1 a1 L1.ample a0 L0.ample (E.arrow 1) (E.arrow 0)
  open Native.Comparison public using (Comparison; comparison)
  module From (choice : Comparison) where
    private module V = Native.Chosen choice
    row3 : T.Row 3 (3 + k) ample
    row3 = R3.From.values V.v3
    row2 : T.Row 2 k3 a3
    row2 = R2.From.values V.v2
    row1 : T.Row 1 k2 a2
    row1 = R1.From.values V.v1
    row0 : T.Row 0 k1 a1
    row0 = R0.From.values V.v0
    module Bottom = Head.At.From range j β k0 L0.k w s0 a0 L0.ample (Z 0) V.v0
    prefix : T.Lower 3 (3 + k) ample row3
    prefix = row2 , D2.From.mapped V.v3 V.v2 V.law2 ,
      row1 , D1.From.mapped V.v2 V.v1 V.law1 ,
      row0 , D0.From.mapped V.v1 V.v0 V.law0 , tt
