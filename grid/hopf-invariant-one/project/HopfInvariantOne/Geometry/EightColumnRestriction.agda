{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EightColumnRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.Degree17RelationFamily as Family
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17SecondLayerEquations as Eq
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) where
  private
    module F = Cof.PointedArrow f using (Cofiber; quotient)
    module Q = Cof.PointedArrow g using (Cofiber)
    module L (n : ℕ) = LES.Sequence g ℤ/2 n using (connecting-injective-if-restriction-zero)
    src = R.CohomologySquares F.Cofiber
    dst = Gr.shift (R.CohomologySquares Q.Cofiber)
    differential = R.layer-map f g
  module On (values : Col.E.Generators src) (u : coHomRed 60 ℤ/2 Q.Cofiber)
    (terms : (j : Fin 5) → Gr.SquareMap.component differential (Col.degree j) .fst (values j) ≡ Eq.At.squares Q.Cofiber u j)
    (kills : (n : ℕ) (v : coHomRed n ℤ/2 C) → coHomFun∙ n g v ≡ 0ₕ∙ n) where
    boundary : (i : ℕ) → coHomRed (suc (Family.shift i)) ℤ/2 F.Cofiber
    boundary i = Col.E.evaluate src values (Family.expression i)
    abstract
      restricts : (i : ℕ) → coHomFun∙ (suc (Family.shift i)) F.quotient (boundary i) ≡ 0ₕ∙ (suc (Family.shift i))
      restricts i = L.connecting-injective-if-restriction-zero n (kills n) (coHomFun∙ n F.quotient (boundary i))
        (Col.E.map-evaluation differential values t ∙ Col.E.generators-evaluation dst _ _ terms t ∙ Family.On.closes Q.Cofiber u i)
        where
        n : ℕ
        n = suc (Family.shift i)
        t : Col.E.Term n
        t = Family.expression i
