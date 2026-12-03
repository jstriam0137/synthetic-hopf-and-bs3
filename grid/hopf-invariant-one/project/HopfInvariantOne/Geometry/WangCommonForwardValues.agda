{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.WangCommonForwardValues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+ˡ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Algebra.WangWindowDegrees as Bounds
import HopfInvariantOne.Algebra.MilnorCoassociativity as Align
import HopfInvariantOne.Geometry.WangCommonSphereWindow as Common
import HopfInvariantOne.Geometry.WangSelectedForwardValues as Values

module At (k n : ℕ) (degree : 2 + n ≡ P.twoPower (5 + k)) (hs : HSpace (S₊∙ (suc n))) where
  private
    J′ = 5 + k
    last = suc k
    module W = Common.At n J′ degree using (b; D; extra; room; covers; module WithHopf)
    module T = W.WithHopf hs using (Continuation; presentation)
    module B (a : ℕ) (h : a ≤ last) = Bounds.Step a J′ (≤-+ˡ {k = 4} h) using (source; target)
    inside : (a : ℕ) → a ≤ last → P.twoPower (4 + a) ≤ W.D
    inside a h = subst (_≤ W.D) (Align.twoPower-agrees (4 + a)) (B.source a h)
  module On (tail : T.Continuation) where
    private module V = Values.Window W.b W.D last W.room inside B.target tail using (Comparison; comparison; module From)
    open V public using (Comparison; comparison)
    module From (choice : Comparison) where
      private
        module R = V.From choice using (values; module Last)
        module L = R.Last (subst (_≤ W.D) degree W.covers) using (Base; Products; steps; observe; computes; reading)
      open R public using (values)
      open L public using (Base; Products; steps; observe; computes; reading)
