{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeProjectiveRestriction where

-- Replace the integral parameter by its projective test. A class
-- on the comparison fibre that vanishes after this restriction
-- already has reading zero, even if it is a transgression.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import AdamsTerms using (H)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

open import ChosenProbe using (c; reads)
open import PointwiseProbeNull using (module P)
import ProbeCalibratedSpace
import ProbeChosenIntegral
open import TowerProbeTests using (module FirstTest)
open import TowerProbeComparison using (module I)
import ProbeComparisonRange as Range
import ProbeWideMark as Wide
import ProbePlusComparison
import ProbeComparisonProduct
import ProbeFirstMonomial
import ProbeJointChoice
import ProbeJointCharacter
import ProbeCharacterInputs
import TowerProbeLines
import TowerProbeSecond
import TowerProbeComparison as Base
import FibreProductCharacter

open P using (U⁺; project)
module A = ProbeCalibratedSpace.Using.From ProbeChosenIntegral.chosen U⁺ project using (W; f; π; r)
open A using (W; f; π; r)
module T₀ = FirstTest
module Q = ProbePlusComparison.On (c , reads)
a : T₀.X →∙ I.Z
a = fst ProbeFirstMonomial.pair
module L = FibreProductCharacter.Over {U⁺} {I.Z} f a Q.base Range.integral
  ProbeJointChoice.connected (Range.pair 39) using (u; X; W′; restrict; module S; module At-test)
open L public using (X; u; W′; restrict)
private

  module F = Exact.Functor ℤ/2 59 using (compose; homotopy)
  module D = ProbeCharacterInputs.Given ProbeFirstMonomial.pair using (i)
  module J = ProbeJointCharacter.With TowerProbeLines.χp TowerProbeSecond.χv′ D.i using (low)
  χ = Wide.character

  abstract
    right : (z : fst (H I.Z 59)) → fst χ (coHomFun∙ 59 r (coHomFun∙ 59 L.S.q z)) ≡
      fst T₀.test (coHomFun∙ 59 a z)
    right z = cong (fst χ) (F.compose r L.S.q z ∙ F.homotopy (L.S.q ∘∙ r) (Base.c ∘∙ π) (λ _ → refl) z
      ∙ sym (F.compose π Base.c z)) ∙ Wide.agrees (coHomFun∙ 59 Base.c z) ∙ J.low z

abstract
  kernel : (z : fst (H W 59)) → coHomFun∙ 59 restrict z ≡ 0ₕ∙ 59 → fst χ z ≡ false
  kernel = L.At-test.kernel χ T₀.test right
