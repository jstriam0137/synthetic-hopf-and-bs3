{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SixForwardBarRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Algebra.MilnorBigraded as BG

module Window (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    module Base = Build.Window (suc b) w room using (a)
    module B = Chain.Window (suc b) w room range using (module Row; module Pair; module SphereTower)
  module On (tower : T.Tower 6 (S₊∙ (Base.a 6))) where
    module Comparison = B.SphereTower 4 tower using (Comparison; comparison)
    module Chosen (data-b : Comparison.Comparison) where
      private
        top = data-b .fst
        kernel = data-b .snd .fst
        module S = B.SphereTower.Start 4 tower top using (first)
        module K = B.SphereTower.Start.Kernel 4 tower top kernel using (second; law)
      abstract
        v0 : B.Row.In.Values (tower .fst) 0
        v0 = S.first
        v0-computes : v0 ≡ S.first
        v0-computes = refl
        v1 : B.Row.In.Values ((tower .snd) .fst) 1
        v1 = K.second
        v1-computes : v1 ≡ K.second
        v1-computes = refl
        v2 : B.Row.In.Values ((tower .snd .snd) .fst) 2
        v2 = data-b .snd .snd .fst
        v3 : B.Row.In.Values ((tower .snd .snd .snd) .fst) 3
        v3 = data-b .snd .snd .snd .snd .fst
        v3-computes : v3 ≡ data-b .snd .snd .snd .snd .fst
        v3-computes = refl
        v4 : B.Row.In.Values ((tower .snd .snd .snd .snd) .fst) 4
        v4 = data-b .snd .snd .snd .snd .snd .snd .fst
        v5 : B.Row.In.Values ((tower .snd .snd .snd .snd .snd) .fst) 5
        v5 = data-b .snd .snd .snd .snd .snd .snd .snd .snd .fst
        law0 : B.Pair.From.Law 4 tower 0 v0 v1
        law0 = K.law
        law1 : B.Pair.From.Law 3 (tower .snd) 1 v1 v2
        law1 = data-b .snd .snd .snd .fst
        law2 : B.Pair.From.Law 2 (tower .snd .snd) 2 v2 v3
        law2 = data-b .snd .snd .snd .snd .snd .fst
        law3 : B.Pair.From.Law 1 (tower .snd .snd .snd) 3 v3 v4
        law3 = data-b .snd .snd .snd .snd .snd .snd .snd .fst
        law4 : B.Pair.From.Law 0 (tower .snd .snd .snd .snd) 4 v4 v5
        law4 = data-b .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst
