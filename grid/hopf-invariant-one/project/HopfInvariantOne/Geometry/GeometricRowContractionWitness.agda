{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricRowContractionWitness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.BoundedRowContractionWitness as Core
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stage
import HopfInvariantOne.Geometry.GeometricHomotopyRows as G

module Window (base w : ℕ) (room : w ≤ base) where
  private
    module T = Stage.Window base w room using (Tower)
    module R = G.Window base w room using (module Layer; module Pair; module O)
  module At (h : ℕ) {X : Pointed₀} (t : T.Tower (4 + h) X) where
    private
      module A = R.Layer (t .fst) using (row)
      module M = R.Layer (t .snd .fst) using (row)
      module D = R.Layer (t .snd .snd .fst) using (row)
      module P = R.Pair {h = 2 + h} {X = X} t using (d)
      module Q = R.Pair {h = suc h} (t .snd) using (d)
    open Core.At.Triple w (λ e → Op.Operations e .fst) A.row M.row D.row P.d Q.d public using (Witness; module Witness)
