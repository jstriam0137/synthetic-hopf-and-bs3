{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ChosenSecondContraction where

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

import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GeometricCompositeHomotopyThroughThree as H

import HopfInvariantOne.Geometry.SixChosenRowContractions as W

module Window (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    X₀ = S₊∙ (Build.Window.a (suc b) w room 6)
  module On (tower : T.Tower 6 X₀) (choice : B.Window.On.Comparison.Comparison b w room range tower) where
    private module C = W.Window.On b w room range tower choice using (W₂; module R₂)
    abstract
      choose : PT.∥ C.W₂ ∥₁
      choose = PT.map build (H.Window.On.Selected.choose b w room range tower choice)
        where
        build : H.Window.On.Selected.Choices b w room range tower choice → C.W₂
        C.R₂.Witness.prior (build κ) = H.Window.On.Selected.With.Second.H₁ b w room range tower choice κ
        C.R₂.Witness.next (build κ) = H.Window.On.Selected.With.Third.H₁ b w room range tower choice κ
        C.R₂.Witness.identity (build κ) = H.Window.On.Selected.With.Third.identity b w room range tower choice κ
