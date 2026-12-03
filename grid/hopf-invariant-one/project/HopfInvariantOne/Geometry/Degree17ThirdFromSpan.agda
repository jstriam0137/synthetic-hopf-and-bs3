{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17ThirdFromSpan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteObservationExpressionKernel as K
import HopfInvariantOne.Geometry.Degree17ThirdRestriction as Obs
import HopfInvariantOne.Geometry.Degree17ThirdExpression as T
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17GeometricComposite as Law
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R

module At {X : Pointed₀} (L : EM.EMCoordinates) (first : EM.Observations X L) where
  private module F = K.At L first using (module E; module S; observations; kills)
  module With {Y : Pointed₀} (p : Y →∙ F.S.next) where
    private
      h = F.S.projection
      module H = Cof.PointedArrow h using (Cofiber)
      module P = Cof.PointedArrow p using (Cofiber)
      module D = LES.Sequence p ℤ/2 74 using (connecting)
    module On (g : Col.E.Generators (R.CohomologySquares H.Cofiber)) (v : T.E.Generators (R.CohomologySquares P.Cofiber))
      (eq : (j : Fin 8) → Gr.SquareMap.component (R.layer-map p h) (T.shift (j .fst)) .fst (v j)
        ≡ Law.At.On.columns H.Cofiber g j) where
      private module A = Obs.At.On p h g v eq using (third; restriction; antecedent; realization)
      CoversAntecedent = (y : coHomRed 75 ℤ/2 X) → coHomFun∙ 75 h y ≡ A.restriction →
        PT.∥ Σ[ t ∈ F.E.Term 75 ] F.E.evaluate (R.CohomologySquares X) F.observations t ≡ y ∥₁
      abstract
        from-span : CoversAntecedent → PT.∥ Σ[ q ∈ coHomRed 74 ℤ/2 Y ] D.connecting .fst q ≡ A.third ∥₁
        from-span covers = A.realization λ y same → PT.rec (ST.squash₂ _ _) (λ { (t , e) →
          sym (cong (coHomFun∙ 75 h) e) ∙ F.kills t }) (covers y same)
