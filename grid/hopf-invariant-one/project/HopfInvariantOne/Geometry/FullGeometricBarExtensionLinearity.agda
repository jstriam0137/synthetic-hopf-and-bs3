{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FullGeometricBarExtensionLinearity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Algebra.BoundedFreeCoefficientNaturality as Free
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Gr
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.GeometricCoefficientAxes as Axes
import HopfInvariantOne.Geometry.GeometricCoefficientBarGenerator as Named
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Bar
import HopfInvariantOne.Geometry.NativeWholeCoefficientProduct as Whole
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (range : Gr.Cutoffs) (s : ℕ) where
    private
      module R = Axes.Window.Row base w room layer using (module L; module In; module G; module Coordinate)
      module E = Ext.Window.Row base w room layer range s using (Values; module By)
      module B = Bar.At range s using (Y; module In)
      O : ℕ → Type₀
      O e = Op.Operations e .fst
      module W = Free.Window w O Op.At.compose using (module Action; module Maps)
      geo : W.Action.Operations R.G.H
      geo = R.G.In.act
      bar : W.Action.Operations B.Y
      bar g e _ = B.In.action g e
      bar-assoc : W.Action.With.Associative B.Y bar
      bar-assoc g f e lo hi all a b z = Whole.At.associative range s g f e z a b
    module From (values : E.Values) where
      map : (g : ℕ) → g ≤ w → AbGroupHom (R.G.H g) (B.Y g)
      map = E.By.extend values
      private
        module M = W.Maps R.G.H B.Y geo bar R.G.Composite.associative bar-assoc map using (module Coordinate; move; Law)
        module N = Named.Window.Row base w room layer range s using (module At)
      module In (t e : ℕ) (i : t ≤ w) (j : t + e ≤ w) (a : O e) where
        private
          module A = R.In t i using (module Cell; module F)
          module F = A.F using (actual; Labels; module To)
          left = compGroupHom (geo t e j a) (map (t + e) j)
          right = compGroupHom (map t i) (bar t e j a)
          cell : (c : F.Labels) → M.Law t e i j a (F.actual c)
          cell c = M.move C.p e i j a u (F.actual c) C.axis align
            where
            module C = A.Cell c using (g; f; a; j; p; lo; axis)
            x : R.G.H C.g .fst
            x = R.Coordinate.coordinate C.j
            u : R.G.H (C.g + C.f) .fst
            u = geo C.g C.f C.lo C.a .fst x
            named : (f : ℕ) (lo : C.g + f ≤ w) (op : O f) →
              map (C.g + f) lo .fst (geo C.g f lo op .fst x) ≡ bar C.g f lo op .fst (values C.j)
            named f lo = N.At.evaluates values C.j f lo
            module D = M.Coordinate C.g x (values C.j) named using (weighted)
            align : (l : C.g + C.f ≤ w) (h : (C.g + C.f) + e ≤ w) → M.Law (C.g + C.f) e l h a u
            align l h = subst (M.Law (C.g + C.f) e l h a)
              (cong (λ q → geo C.g C.f q C.a .fst x) (isProp≤ l C.lo))
              (D.weighted C.f e l h C.a a)
        abstract
          linear : (x : R.G.H t .fst) → map (t + e) j .fst (geo t e j a .fst x) ≡ bar t e j a .fst (map t i .fst x)
          linear = F.To.agree (B.Y (t + e)) left right cell
