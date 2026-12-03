{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricHomotopyRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Algebra.BoundedOperationMaps as Maps
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GeometricCoefficientAxes as Axes
import HopfInvariantOne.Geometry.GeometricCoefficientBoundary as Boundary
import HopfInvariantOne.Geometry.FreeLayerBoundedAgreement as Agree

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Stages.Window base w room using (Layer; Tower)
  module O = Maps.At w (λ e → Op.Operations e .fst) using (Row; Map; module Row; module Map; then; sum; id; zero-map)
  module Layer {h : ℕ} {X : Pointed₀} (t : T.Layer h X) where
    module A = Axes.Window.Row base w room t using (k; ample; module L; module Coordinate; module G)
    private module L = T.Layer t using (module S)
    Z = PointedArrow.Cofiber L.S.projection
    row : O.Row
    O.Row.Gr row = A.G.H
    O.Row.act row = A.G.In.act
    module Compare (Y : O.Row) (f q : O.Map row Y) where
      module P = Agree.Window.Row.Into.Pair base w room t (O.Row.Gr Y) (O.Row.act Y) (O.Map.at f) (O.Map.at q)
        (O.Map.linear f) (O.Map.linear q) using (OnGenerators; module In)
      all : (t : ℕ) (i : t ≤ w) → P.OnGenerators → (x : A.G.H t .fst) →
        O.Map.at f t i .fst x ≡ O.Map.at q t i .fst x
      all = P.In.agree
  module Pair {h : ℕ} {X : Pointed₀} (t : T.Tower (2 + h) X) where
    module First = Layer (t .fst) using (row; Z; module A)
    module Next = Layer (t .snd .fst) using (row; Z; module A)
    private
      module L = T.Layer (t .fst) using (module S)
      module U = T.Layer (t .snd .fst) using (module S)
      module D = Boundary.At U.S.projection L.S.projection Next.A.k w Next.A.ample First.A.ample using (d; module In)
    d : O.Map Next.row First.row
    O.Map.at d r _ = D.d r
    O.Map.linear d g e b l a = D.In.linear g e l a
