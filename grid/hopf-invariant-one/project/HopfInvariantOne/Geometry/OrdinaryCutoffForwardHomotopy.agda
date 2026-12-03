{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OrdinaryCutoffForwardHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.HITs.Sn.Base using (S₊∙)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Bar
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Narrow
import HopfInvariantOne.Geometry.RestrictedBarTowerPullback as Pull
import HopfInvariantOne.Geometry.RestrictedBarHomotopyInduction as Induct
import HopfInvariantOne.Geometry.TwoWindowBarAugmentation as Units
import HopfInvariantOne.Geometry.OrdinaryCutoffBarHeadAgreement as Head

module Window (base w v : ℕ) (room : w ≤ base) (fits : v ≤ w) (range : G.Cutoffs) where
  private
    small = ≤-trans fits room
    module S = Stages.Window base w room using (Tower; module Layer)
    module T = Stages.Window base v small using (Tower; module Layer)
    module W = Bar.Window base w room range using (module Row; module SphereTower)
    module V = Bar.Window base v small range using (module Row; module SphereTower)
    module R = Narrow.Window base w v room fits range using (module Row; module Pair; restrict-tail)
    module P = Pull.Window base w v room fits range using (Map; module Row; module Pair; pull-tail)
  module At (h : ℕ) (wide : S.Tower (2 + h) (S₊∙ (suc ((2 + h) + base))))
    (aux : T.Tower (2 + h) (S₊∙ (suc ((2 + h) + base))))
    (m : P.Map (2 + h) wide aux (idfun∙ _)) where
    private
      module F = S.Layer (wide .fst) using (module S)
      module G′ = T.Layer (aux .fst) using (module S)
      module D = R.Row (wide .fst) using (k; cap; ample; module Change)
      module E = V.Row (aux .fst) using (ample)
      module Z = Head.At range D.k w v fits D.cap D.ample E.ample F.S.projection G′.S.projection (m .fst) (m .snd .fst) using (module From)
    module From (b : W.SphereTower.Comparison h wide) (c : V.SphereTower.Comparison h aux) where
      private
        module A = W.SphereTower.Start h wide (b .fst) using (first; module Kernel)
        module B = V.SphereTower.Start h aux (c .fst) using (first; module Kernel)
        module A₁ = A.Kernel (b .snd .fst) using (second; law)
        module B₁ = B.Kernel (c .snd .fst) using (second; law)
        f₀ = D.Change.restrict 0 A.first
        f₁ = R.Row.Change.restrict (wide .snd .fst) 1 A₁.second
        g₀ = P.Row.From.values wide aux (idfun∙ _) m 0 B.first
        g₁ = P.Row.From.values (wide .snd) (aux .snd) (m .fst) (m .snd .snd) 1 B₁.second
        left = R.Pair.Restrict.square h wide 0 A.first A₁.second A₁.law
        right = P.Pair.chain h wide aux (idfun∙ _) m 0 B.first B₁.second B₁.law
        ls = R.restrict-tail h wide 0 A.first A₁.second (b .snd .snd)
        rs = P.pull-tail h wide aux (idfun∙ _) m 0 B.first B₁.second (c .snd .snd)
        module I = Induct.Window.At.Maps base w v room fits range h wide f₀ g₀ f₁ g₁ ls rs left right using (module H; module Under)
        same : I.H.Agrees
        same r i x = Z.From.augmented A.first B.first r i x
          (Units.Pair.From.agrees base w v h room fits range wide aux (b .fst) (c .fst) r i x)
      open I.Under same public using (Homotopy; choose)
      -- The first coefficient in the homotopy is reconstructed from its
      -- kernel splitting. Subsequent coefficients lie in its tail.
      initial : Homotopy → R.Row.In.Values (wide .snd .fst) 0
      initial δ = I.H.With.values same (δ .fst)
