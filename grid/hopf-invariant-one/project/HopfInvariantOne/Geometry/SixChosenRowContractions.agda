{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SixChosenRowContractions where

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

import HopfInvariantOne.Geometry.GeometricFourCompositeRows as Four

import HopfInvariantOne.Geometry.GeometricRowContractionWitness as Contract

module Window (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower; module Layer)
    X₀ = S₊∙ (Build.Window.a (suc b) w room 6)
  module On (tower : T.Tower 6 X₀) (choice : B.Window.On.Comparison.Comparison b w room range tower) where
    private
      X₁ = Stages.Window.Layer.S.next {base = suc b} {w = w} {room = room} {h = 5} {X = X₀} (tower .fst)
      X₂ = Stages.Window.Layer.S.next {base = suc b} {w = w} {room = room} {h = 4} {X = X₁} (tower .snd .fst)
      module C = Four.Window.On.Chosen b w room range tower choice using (module M₁; module M₂; module M₃)
    module R₁ = Contract.Window.At (suc b) w room 2 {X = X₀} tower using (Witness; module Witness)
    W₁ : Type₀
    W₁ = R₁.Witness C.M₁.c
    module R₂ = Contract.Window.At (suc b) w room 1 {X = X₁} (tower .snd ) using (Witness; module Witness)
    W₂ : Type₀
    W₂ = R₂.Witness C.M₂.c
    module R₃ = Contract.Window.At (suc b) w room 0 {X = X₂} (tower .snd .snd ) using (Witness; module Witness)
    W₃ : Type₀
    W₃ = R₃.Witness C.M₃.c
