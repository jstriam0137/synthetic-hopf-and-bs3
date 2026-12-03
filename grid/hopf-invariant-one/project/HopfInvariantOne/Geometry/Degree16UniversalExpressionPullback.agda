{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree16UniversalExpressionPullback where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17SecondLayerEquations as Eq
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
V = EM∙ ℤ/2 60
u : coHomRed 60 ℤ/2 V
u = ST.∣ idfun∙ V ∣₂
module At {C : Pointed₀} (read : C →∙ V) where
  private
    source target : Gr.SquareGroups
    source = Gr.shift (R.CohomologySquares V)
    target = Gr.shift (R.CohomologySquares C)
    cmp : Gr.SquareMap source target
    cmp = Gr.shift-map (R.pullback read)
    g = Eq.At.squares V u
    h = Eq.At.squares C ST.∣ read ∣₂
    same : (j : Fin 5) → coHomFun∙ (suc (Col.degree j)) read (g j) ≡ h j
    same j = Sq.SqRed⁺-natural 60 (suc (Five.shift j)) read u
      ∙ cong (Sq.SqRed⁺ 60 (suc (Five.shift j))) (cong ST.∣_∣₂ (∘∙-idʳ read))
  abstract
    compare : (t : Col.E.Term 75) → coHomFun∙ 76 read (Col.E.evaluate source g t) ≡ Col.E.evaluate target h t
    compare t = Col.E.map-evaluation {M = source} {N = target} cmp g t
      ∙ Col.E.generators-evaluation target (λ j → coHomFun∙ (suc (Col.degree j)) read (g j)) h same t
