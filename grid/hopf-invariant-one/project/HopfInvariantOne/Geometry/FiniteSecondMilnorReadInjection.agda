{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteSecondMilnorReadInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.SixForwardBarRows as B

open import Cubical.Algebra.Group.Morphisms using (isInjective)
import HopfInvariantOne.Geometry.FiniteSecondMilnorRead as Target

import HopfInvariantOne.Geometry.UseSecondContraction as Apply
import HopfInvariantOne.Geometry.ChosenSecondContraction as Lift

module Window (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    X₀ = S₊∙ (Build.Window.a (suc b) w room 6)
  module On (tower : T.Tower 6 X₀) where
    module Chosen (choice : B.Window.On.Comparison.Comparison b w room range tower) where
      abstract
        injective : (r : ℕ) (i : r ≤ w) → isInjective (Target.Window.On.Chosen.read b w room range tower choice r i)
        injective = Apply.Window.On.Chosen.injective b w room range tower choice (Lift.Window.On.choose b w room range tower choice)
