{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17FiniteThirdRealization where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17ThirdFromSpan as Cover
import HopfInvariantOne.Geometry.Degree17ThirdExpression as T
import HopfInvariantOne.Geometry.Degree17EightRelationStage as Eight
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as One
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.FiniteEMGeneratorRealization as Real
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Sq

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.Next.R.RealizationData r) where
  private
    module F = Five.At.Stage.R.Chosen 59 r using (module S; layer-generator)
    module E = Eight.At.Next.R.Chosen r s using (module S; layer-generator; differential-on-generator)
    module C = Cof.PointedArrow E.S.projection using (Cofiber; quotient)
    module P = LES.Sequence E.S.projection ℤ/2 74 using (connecting; quotient-connecting-zero)
    module S = Cover.At.With.On (Five.At.L 59) (r .fst) E.S.projection F.layer-generator E.layer-generator E.differential-on-generator
      using (CoversAntecedent; from-span)
  third : coHomRed 75 ℤ/2 C.Cofiber
  third = T.E.evaluate (Sq.CohomologySquares C.Cofiber) E.layer-generator T.third
  CoversAntecedent = S.CoversAntecedent
  module Given (covers : CoversAntecedent) where
    private
      null : coHomFun∙ 75 C.quotient third ≡ 0ₕ∙ 75
      null = PT.rec (ST.squash₂ _ _) (λ { (w , e) → sym (cong (coHomFun∙ 75 C.quotient) e) ∙ P.quotient-connecting-zero w }) (S.from-span covers)
    module Next = Real.GeneratorStep E.S.projection One.coordinates (λ _ → third) (λ _ → null)
      using (RealizationData; merely-realize)
    exists : PT.∥ Next.RealizationData ∥₁
    exists = Next.merely-realize
