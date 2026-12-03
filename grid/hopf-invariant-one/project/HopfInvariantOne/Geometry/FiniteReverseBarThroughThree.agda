{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteReverseBarThroughThree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Gr
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteGeometricBarAugmentation as Head
import HopfInvariantOne.Geometry.FiniteGeometricBarAdvance as Advance
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.ReverseGeometricBarChainSquare as Square

module Window (base w : ℕ) (room : w ≤ base) (range : Gr.Cutoffs) where
  private
    module T = Stages.Window base w room using (Tower)
    module A = Build.Window base w room using (a)
  module At (h : ℕ) (t : T.Tower (4 + h) (S₊∙ (A.a (4 + h)))) where
    private
      module S = Head.Window.At base w room (2 + h) t range using (head; next; square; module Homogeneous; module Cell; on-generator)
      module E₀ = Ext.Window.Row base w room (t .fst) range 0 using (Values; module By; module L; module Generator)
      module E₁ = Ext.Window.Row base w room (t .snd .fst) range 1 using (Values; module By)
      module E₂ = Ext.Window.Row base w room (t .snd .snd .fst) range 2 using (Values; module By)
      module E₃ = Ext.Window.Row base w room (t .snd .snd .snd .fst) range 3 using (Values; module By)
    u₀ : E₀.Values
    u₀ j = Bar.In.section range r .fst (S.Homogeneous.augmentation r (E₀.L.within j) .fst (E₀.Generator.element j))
      where r = E₀.L.offset j
    u₁ : E₁.Values
    u₁ = S.Cell.preimage
    open S public using (square) renaming (head to row₀; next to row₁)
    private
      module First = Square.Window.Pair.From base w room range (2 + h) t 0 u₀ u₁ using (Law; complete)
    abstract
      square₁ : First.Law
      square₁ = First.complete S.on-generator
    private
      module Lift₂ = Advance.Window.At.Out base w room {h = suc h} t range 0 (E₁.By.extend u₁) (E₀.By.extend u₀) square₁
        using (values; map; generator-square)
    u₂ : E₂.Values
    u₂ = Lift₂.values
    open Lift₂ public using () renaming (map to row₂)
    private module Second = Square.Window.Pair.From base w room range (suc h) (t .snd) 1 u₁ u₂ using (Law; complete)
    abstract
      square₂ : Second.Law
      square₂ = Second.complete Lift₂.generator-square
    private
      module Lift₃ = Advance.Window.At.Out base w room {h = h} (t .snd) range 1 (E₂.By.extend u₂) (E₁.By.extend u₁) square₂
        using (values; map; generator-square)
    u₃ : E₃.Values
    u₃ = Lift₃.values
    open Lift₃ public using () renaming (map to row₃)
    private module Third = Square.Window.Pair.From base w room range h (t .snd .snd) 2 u₂ u₃ using (Law; complete)
    abstract
      square₃ : Third.Law
      square₃ = Third.complete Lift₃.generator-square
