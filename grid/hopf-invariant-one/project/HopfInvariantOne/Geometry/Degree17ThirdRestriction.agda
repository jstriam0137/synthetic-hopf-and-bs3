{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17ThirdRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.Degree17ThirdExpression as T
import HopfInvariantOne.Geometry.Degree17RelationFamily as Family
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17GeometricComposite as Law
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Layer

-- A finite condition in degree 75 suffices for the literal third-column realization.
module At {A B C : Pointed₀} (f : A →∙ B) (h : B →∙ C) where
  private
    module F = Cof.PointedArrow f using (Cofiber; quotient)
    module H = Cof.PointedArrow h using (Cofiber)
    module D = LES.Sequence h ℤ/2 75 using (connecting; kernel-connecting-image-restriction)
    module L = LES.Sequence f ℤ/2 74 using (connecting; kernel-quotient-image-connecting)
    map = R.layer-map f h
    sqF = R.CohomologySquares F.Cofiber
    sqH = R.CohomologySquares H.Cofiber
  module On (g : Col.E.Generators sqH) (v : T.E.Generators sqF)
    (eq : (j : Fin 8) → Gr.SquareMap.component map (T.shift (j .fst)) .fst (v j)
      ≡ Law.At.On.columns H.Cofiber g j) where
    third : coHomRed 75 ℤ/2 F.Cofiber
    third = T.E.evaluate sqF v T.third
    restriction : coHomRed 75 ℤ/2 B
    restriction = coHomFun∙ 75 F.quotient third
    abstract
      closed : D.connecting .fst restriction ≡ 0ₕ∙ 76
      closed = T.E.map-evaluation map v T.third ∙ T.E.generators-evaluation (Gr.shift sqH)
        _ _ eq T.third ∙ Law.At.On.closes H.Cofiber g
      antecedent : PT.∥ Σ[ y ∈ coHomRed 75 ℤ/2 C ] coHomFun∙ 75 h y ≡ restriction ∥₁
      antecedent = D.kernel-connecting-image-restriction restriction closed
      realization : ((y : coHomRed 75 ℤ/2 C) → coHomFun∙ 75 h y ≡ restriction → coHomFun∙ 75 h y ≡ 0ₕ∙ 75)
        → PT.∥ Σ[ q ∈ coHomRed 74 ℤ/2 A ] L.connecting .fst q ≡ third ∥₁
      realization zero = L.kernel-quotient-image-connecting third
        (PT.rec (ST.squash₂ _ _) (λ { (y , p) → sym p ∙ zero y p }) antecedent)
