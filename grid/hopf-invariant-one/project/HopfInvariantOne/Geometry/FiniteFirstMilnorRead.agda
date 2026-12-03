{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteFirstMilnorRead where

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
    Page : ℕ → AbGroup ℓ-zero
    Page = Rows.Window.Triple.Cell.Page (suc b) w room range 2 {X = X₀} tower 0
    module Chosen (choice : B.Window.On.Comparison.Comparison b w room range tower) where
      private open B.Window.On.Chosen b w room range tower choice using (v0; v1; v2; law0; law1)
      read : (t : ℕ) → t ≤ w → AbGroupHom (Page t) (BG.CohomologyPositive t 0)
      read = Rows.Window.Triple.From.In.read (suc b) w room range 2 {X = X₀} tower 0 v0 v1 v2 law0 law1
