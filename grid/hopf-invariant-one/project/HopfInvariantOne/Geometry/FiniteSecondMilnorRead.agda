{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteSecondMilnorRead where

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

module Window (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    X₀ = S₊∙ (Build.Window.a (suc b) w room 6)
  module On (tower : T.Tower 6 X₀) where
    private
      X₁ = Stages.Window.Layer.S.next {base = suc b} {w = w} {room = room} {h = 5} {X = X₀} (tower .fst)
    Page : ℕ → AbGroup ℓ-zero
    Page = Rows.Window.Triple.Cell.Page (suc b) w room range 1 {X = X₁} (tower .snd) 1
    module Chosen (choice : B.Window.On.Comparison.Comparison b w room range tower) where
      private open B.Window.On.Chosen b w room range tower choice using (v1; v2; v3; law1; law2)
      read : (t : ℕ) → t ≤ w → AbGroupHom (Page t) (BG.CohomologyPositive t 1)
      read = Rows.Window.Triple.From.In.read (suc b) w room range 1 {X = X₁} (tower .snd) 1 v1 v2 v3 law1 law2
