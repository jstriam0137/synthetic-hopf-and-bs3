{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.UseThirdContraction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.SixForwardBarRows as B
import HopfInvariantOne.Geometry.FiniteBarRowReader as Rows

open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteOneSidedRowInjection as I
import HopfInvariantOne.Geometry.FiniteReverseBarThroughThree as U
import HopfInvariantOne.Geometry.SixChosenRowContractions as W
import HopfInvariantOne.Geometry.FiniteThirdMilnorRead as Target

module Window (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    X₀ = S₊∙ (Build.Window.a (suc b) w room 6)
  module On (tower : T.Tower 6 X₀) where
    private
      X₁ = Stages.Window.Layer.S.next {base = suc b} {w = w} {room = room} {h = 5} {X = X₀} (tower .fst)
      X₂ = Stages.Window.Layer.S.next {base = suc b} {w = w} {room = room} {h = 4} {X = X₁} (tower .snd .fst)
    module Chosen (choice : B.Window.On.Comparison.Comparison b w room range tower) where
      private module C = W.Window.On b w room range tower choice using (W₃; module R₃)
      abstract
        injective : PT.∥ C.W₃ ∥₁ → (r : ℕ) (i : r ≤ w) → isInjective (Target.Window.On.Chosen.read b w room range tower choice r i)
        injective choices r i = PT.rec (isPropIsInjective reader) with-homotopy choices
          where
          reader : AbGroupHom (Target.Window.On.Page b w room range tower r) (BG.CohomologyPositive r 2)
          reader = Target.Window.On.Chosen.read b w room range tower choice r i
          with-homotopy : C.W₃ → isInjective reader
          with-homotopy κ = I.Window.At.From.With.injective (suc b) w room range 0 {X = X₂} (tower .snd .snd) 2
            (B.Window.On.Chosen.v2 b w room range tower choice)
            (B.Window.On.Chosen.v3 b w room range tower choice)
            (B.Window.On.Chosen.v4 b w room range tower choice)
            (B.Window.On.Chosen.law2 b w room range tower choice)
            (B.Window.On.Chosen.law3 b w room range tower choice)
            (U.Window.At.u₂ (suc b) w room range 2 tower)
            (U.Window.At.u₃ (suc b) w room range 2 tower)
            (C.R₃.Witness.prior κ)
            (C.R₃.Witness.next κ)
            r i
            (U.Window.At.square₃ (suc b) w room range 2 tower r i)
            (C.R₃.Witness.identity κ r i)
