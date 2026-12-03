{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricCompositeHeadLift where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.GeometricCompositeHeadCycles as Head
import HopfInvariantOne.Geometry.GeometricHomotopyExtensionRows as Rows
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build

module Window (base w : ℕ) (room : w ≤ base) where
  private module Gs = Build.Window base w room using (a)
  module R = Rows.Window base w room using (module T; module O; module Layer; module Pair)
  module At (h : ℕ) (t : R.T.Tower (2 + h) (S₊∙ (Gs.a (2 + h)))) (range : G.Cutoffs) where
    module C = Head.Window.At base w room h t range using (module F; module Start)
    private module P = R.Pair {h = h} {X = S₊∙ (Gs.a (2 + h))} t using (d; Values; module From; module First; module Next)
    module Start (σ : C.F.TopSection) (κ : C.Start.B₀.Kernels σ) where
      private
        module A (r : ℕ) (b : r ≤ w) = C.Start.In σ r b using (defect; module Lifts)
        module L = P.First.A.L using (L; offset; within)
        module X = P.First.A.Coordinate using (coordinate)
      values : P.Values
      values j = A.Lifts.lift (L.offset j) (L.within j) κ .fst (X.coordinate j)
      H₀ : R.O.Map P.First.row P.Next.row
      H₀ = P.From.Hₛ values
      private module N = P.From values using (bare)
      on-generator : (j : Fin (EMCoordinates.count L.L)) → let r = L.offset j ; b = L.within j ; x = X.coordinate j in
        R.O.Map.at P.d r b .fst (R.O.Map.at H₀ r b .fst x) ≡ A.defect r b .fst x
      on-generator j = cong (R.O.Map.at P.d r b .fst) (N.bare j) ∙ A.Lifts.covers r b κ (X.coordinate j)
        where
        r = L.offset j
        b = L.within j
      module Full (c₀ : R.O.Map P.First.row P.First.row)
        (computes : (r : ℕ) (b : r ≤ w) (x : R.O.Row.Gr P.First.row r .fst) → R.O.Map.at c₀ r b .fst x ≡ A.defect r b .fst x) where
        private module M = R.Layer.Compare (t .fst) P.First.row (R.O.then H₀ P.d) c₀ using (all)
        identity : (r : ℕ) (b : r ≤ w) (x : R.O.Row.Gr P.First.row r .fst) →
          R.O.Map.at P.d r b .fst (R.O.Map.at H₀ r b .fst x) ≡ R.O.Map.at c₀ r b .fst x
        identity r b = M.all r b (λ j → on-generator j ∙ sym (computes (L.offset j) (L.within j) (X.coordinate j)))
