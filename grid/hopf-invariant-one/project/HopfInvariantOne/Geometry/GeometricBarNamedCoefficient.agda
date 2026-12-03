{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricBarNamedCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteFreeLayerBarOperation as Operation
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.FreeBarGradedCoefficientAction as Bar
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (range : G.Cutoffs) (s : ℕ) where
    private module R = Ext.Window.Row base w room layer range s using (Values; module By; module L)
    module At (j : Fin (EMCoordinates.count R.L.L)) (e : ℕ) (b : R.L.offset j + e ≤ w) (values : R.Values) where
      private
        g = R.L.offset j
        module F = R.By values (g + e) b using (extend)
        module A = Bar.At.In range s g e using (eval; named)
        module C = Operation.Window.Row.At base w room layer range s j e b values using (geometric; module Into)
      abstract
        evaluates : (α : Op.At.Free e .fst) →
          F.extend .fst (C.geometric .fst α) ≡ A.eval (values j) .fst α
        evaluates = C.Into.evaluates (A.eval (values j)) (A.named (values j))
