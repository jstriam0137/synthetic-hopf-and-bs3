{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SteenrodLayerRealization where

-- The actual cohomology layer differential is a map of graded square
-- modules.  In particular the previously constructed coordinate lifts
-- realize every finite additive Steenrod expression in their generators.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.GradedSquareSpan
open import HopfInvariantOne.Geometry.SteenrodConnecting
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC
import HopfInvariantOne.Geometry.FiniteEMGeneratorRealization as GR

open SquareGroups
open SquareMap

CohomologySquares : Pointed₀ → SquareGroups
CohomologySquares X .groups d = coHomRedGr d ℤ/2 X
CohomologySquares X .squares d i = SqRed⁺Hom d i

pullback : {A B : Pointed₀} (f : A →∙ B)
  → SquareMap (CohomologySquares B) (CohomologySquares A)
pullback f .component d = coHomHom∙ d f
pullback f .commutes d i x = SqRed⁺-natural d i f x

layer-map : {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C)
  → SquareMap (CohomologySquares (PointedArrow.Cofiber f))
    (shift (CohomologySquares (PointedArrow.Cofiber g)))
layer-map f g .component d = LC.Differential.differential f g ℤ/2 d
layer-map f g .commutes d i x = sym (Layers.Sq-layer-differential f g d i x)

module RealizedExpressions {A B : Pointed₀} (previous : A →∙ B) (L : EMCoordinates)
  (boundaries : (j : Fin (EMCoordinates.count L))
    → coHomRed (suc (EMCoordinates.degree L j)) ℤ/2 (PointedArrow.Cofiber previous))
  (cycles : (j : Fin (EMCoordinates.count L))
    → coHomFun∙ (suc (EMCoordinates.degree L j)) (PointedArrow.quotient previous) (boundaries j)
      ≡ 0ₕ∙ (suc (EMCoordinates.degree L j))) where

  module R = GR.GeneratorStep previous L boundaries cycles
  module E = Expressions (Fin (EMCoordinates.count L)) (EMCoordinates.degree L)

  module Chosen (realization : R.RealizationData) where
    module G = R.Chosen realization

    source : SquareGroups
    source = CohomologySquares G.C.Cofiber

    target : SquareGroups
    target = shift (CohomologySquares (PointedArrow.Cofiber previous))

    actual-layer-map : SquareMap source target
    actual-layer-map = layer-map G.S.projection previous

    differential-on-expression : {d : ℕ} (t : E.Term d)
      → actual-layer-map .component d .fst (E.evaluate source G.layer-generator t)
        ≡ E.evaluate target boundaries t
    differential-on-expression t = E.map-evaluation actual-layer-map G.layer-generator t
      ∙ E.generators-evaluation target _ boundaries G.differential-on-generator t
