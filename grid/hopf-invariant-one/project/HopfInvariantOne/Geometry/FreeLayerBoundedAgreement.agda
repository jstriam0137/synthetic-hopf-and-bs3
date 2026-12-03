{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeLayerBoundedAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Algebra.BoundedRowRegrading as Change
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.GeometricCoefficientAxes as Axes
import HopfInvariantOne.Geometry.FreeLayerGeneratorAgreement as Agree

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    private
      module R = Axes.Window.Row base w room layer using (module L; module G; module In; module Coordinate)
      module A = Agree.Window.Row base w room layer using (module In)
    module Into (Y : ℕ → AbGroup ℓ-zero)
      (op : (g e : ℕ) → g + e ≤ w → Op.Operations e .fst → AbGroupHom (Y g) (Y (g + e))) where
      RowMap : Type₀
      RowMap = (u : ℕ) → u ≤ w → AbGroupHom (R.G.H u) (Y u)
      Linear : RowMap → Type₀
      Linear m = (g e : ℕ) (b : g ≤ w) (c : g + e ≤ w) (a : Op.Operations e .fst) (x : R.G.H g .fst) →
        m (g + e) c .fst (R.G.In.act g e c a .fst x) ≡ op g e c a .fst (m g b .fst x)
      module Pair (f q : RowMap) (lf : Linear f) (lq : Linear q) where
        OnGenerators : Type₀
        OnGenerators = (j : Fin (EMCoordinates.count R.L.L)) → let g = R.L.offset j ; b = R.L.within j ; x = R.Coordinate.coordinate j in
          f g b .fst x ≡ q g b .fst x
        module In (t : ℕ) (bound : t ≤ w) where
          private
            module S = R.In t bound using (module F; module Cell)
            module P = A.In t bound using (module Cell; module Maps)
            operation : (i : S.F.Labels) → Y (S.Cell.g i) .fst → Y t .fst
            operation i y = subst (λ u → Y u .fst) (S.Cell.p i) (op (S.Cell.g i) (S.Cell.f i) (S.Cell.lo i) (S.Cell.a i) .fst y)
            module Map (m : RowMap) (lm : Linear m) (i : S.F.Labels) where
              private
                module C = S.Cell i using (g; f; lo; p; a; j; axis)
                module D = P.Cell i using (geometric; coordinate; generates)
                x : R.G.H C.g .fst
                x = D.coordinate
                z : R.G.H (C.g + C.f) .fst
                z = R.G.In.act C.g C.f C.lo C.a .fst x
              at-axis : m t bound .fst (D.geometric x) ≡ operation i (m C.g (R.L.within C.j) .fst x)
              at-axis = cong (m t bound .fst) (D.generates ∙ sym C.axis)
                ∙ Change.At.natural R.G.H Y w m C.p C.lo bound z
                ∙ cong (subst (λ u → Y u .fst) C.p) (lm C.g C.f (R.L.within C.j) C.lo C.a x)
            module Both = P.Maps Y f q operation (Map.at-axis f lf) (Map.at-axis q lq) using (agree)
          abstract
            agree : OnGenerators → (x : R.G.H t .fst) → f t bound .fst x ≡ q t bound .fst x
            agree = Both.agree
