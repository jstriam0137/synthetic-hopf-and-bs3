{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ReverseGeometricBarChainSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Gr
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeLayerBoundedAgreement as Agree
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Eval
import HopfInvariantOne.Geometry.NativeWholeCoefficientDifferential as Chain
import HopfInvariantOne.Geometry.GeometricCoefficientAxes as Axes
import HopfInvariantOne.Geometry.GeometricCoefficientBoundary as Boundary
import HopfInvariantOne.Geometry.FullGeometricBarExtensionLinearity as Linear
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.FreeLayerNamedCoordinate as Named

module Window (base w : ℕ) (room : w ≤ base) (range : Gr.Cutoffs) where
  private module T = Stages.Window base w room using (Layer; Tower)
  module Pair (h : ℕ) {X : Pointed₀} (tower : T.Tower (2 + h) X) (s : ℕ) where
    private
      low = tower .fst
      high = tower .snd .fst
      module L = T.Layer low using (module S)
      module U = T.Layer high using (module S; L; offset; within)
      module R = Axes.Window.Row base w room high using (k; ample; module G)
      module P = Axes.Window.Row base w room low using (ample)
      module B = Eval.At range s using (Y; module In)
      module D = Boundary.At U.S.projection L.S.projection R.k w R.ample P.ample using (d; module In)
      module E₀ = Ext.Window.Row base w room low range s using (Values; module By)
      module E₁ = Ext.Window.Row base w room high range (suc s) using (Values; module By; module Generator)
      module Test = Agree.Window.Row.Into base w room high B.Y (λ g e b → B.In.action g e) using (RowMap; Linear; module Pair)
      module Native (r : ℕ) = Bar.In range r using (differential)
    module From (u : E₀.Values) (v : E₁.Values) where
      private
        module L₀ = Linear.Window.Row.From base w room low range s u using (map; module In)
        module L₁ = Linear.Window.Row.From base w room high range (suc s) v using (map; module In)
        left right : Test.RowMap
        left r b = compGroupHom (L₁.map r b) (Native.differential r s)
        right r b = compGroupHom (D.d r) (L₀.map r b)
        equiv-left : Test.Linear left
        equiv-left g e i j a x = cong (Native.differential (g + e) s .fst) (L₁.In.linear g e i j a x)
          ∙ Chain.At.On.commutes range s g e (L₁.map g i .fst x) a
        equiv-right : Test.Linear right
        equiv-right g e i j a x = cong (L₀.map (g + e) j .fst) (D.In.linear g e j a x)
          ∙ L₀.In.linear g e i j a (D.d g .fst x)
        module M = Test.Pair left right equiv-left equiv-right using (OnGenerators; module In)
      OnGenerators : Type₀
      OnGenerators = (j : Fin (EMCoordinates.count U.L)) → let r = U.offset j ; b = U.within j ; z = E₁.Generator.element j in
        left r b .fst z ≡ right r b .fst z
      Law : Type₀
      Law = (t : ℕ) (b : t ≤ w) (x : R.G.H t .fst) → left t b .fst x ≡ right t b .fst x
      abstract
        complete : OnGenerators → Law
        complete bare t b = M.In.agree t b on-named
          where
          on-named : M.OnGenerators
          on-named j = cong (left (U.offset j) (U.within j) .fst) (sym (N.agrees range (suc s)))
            ∙ bare j ∙ cong (right (U.offset j) (U.within j) .fst) (N.agrees range (suc s))
            where module N = Named.Window.Row.At.In base w room high j using (agrees)
