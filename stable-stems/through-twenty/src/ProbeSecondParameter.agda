{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeSecondParameter where

-- The parameter contributes nothing to degree 52. This gives
-- surjectivity from U⁺ and injectivity on passage to the projective test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

open import ChosenProbe using (c; reads)
open import PointwiseProbeNull using (module P)
import ProbeCalibratedSpace
import ProbeChosenIntegral
open import TowerProbeComparison using (module I)
import ProbeComparisonProduct
import ProbeComparisonRange as Range
import ProbePlusComparison
import ProbeComparisonProduct
import ProbeJointChoice
import TowerProbeComparison as Base

open P using (U⁺; project)
module Actual = ProbeCalibratedSpace.Using ProbeChosenIntegral.chosen using (q; along-third; module From)
module A = Actual.From U⁺ project using (W; f; π; r; D; to-X; to-U)
open A using (W; f; r; to-U)
module Q = ProbePlusComparison.On (c , reads)
open import ProbeProjectiveRestriction using (a; restrict)
open import ProbeProjectiveSignals using (parameter)
open import Cubical.Data.Sum.Base using (inl; inr)
open import ProbeMatchClasses using (X; V; fourth) renaming (r to r₀)
open import TowerProbe using (G)
open import ProbeWideTail using (line)
import ProbeMatchReduction as R
import ProbeIntegralEquation
import ProbeIntegralLoopClasses as Letters
import TowerProbeBaseKernel
import ProbeComparisonRetract
import ProbeCharacterInputs
import StableFiberPullback
import FibreProductKernel
module F = Exact.Functor ℤ/2 52

abstract
  first : SqRed⁺ 51 1 ∣ X ∣₂ ≡ 0ₕ∙ 52
  first = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl)
    ∙ cong (coHomFun∙ 52 project) ProbeIntegralEquation.first ∙ pres1 (snd (coHomHom∙ 52 project))

module L = StableFiberPullback.At.Range 40 f (isConnectedSubtr 42 4 Q.middle)
  ProbeJointChoice.connected ℤ/2 52 (29 , refl)
private
  module J = R.Over to-U line X V (λ _ → refl) fourth first restrict r₀ a (λ _ → refl) using (fifth)
  module K₂ = FibreProductKernel.Over 52 (28 , refl) (29 , refl) {U⁺} {I.Z} f a
    Q.base Range.integral ProbeJointChoice.connected (Range.pair 39) using (kernel; right)
  module D = ProbeComparisonProduct.Split 52 (28 , refl) {U⁺} {I.Z} Q.base Range.integral
    using (combine; l; p; q; r)
  module K₀ = TowerProbeBaseKernel.From (c , reads) using (mono53)
  module Z = ProbeComparisonProduct.Along 53 (27 , refl) {U⁺} {G} {I.Z}
    Q.base Range.source Range.integral project using (mono)
  module N = ProbeComparisonRetract.Using ProbeChosenIntegral.chosen using (mono)
  abstract
    drop : (z : fst (H I.Z 52)) → coHomFun∙ 52 parameter z ≡ 0ₕ∙ 52
    drop z = T.rec (squash₂ (coHomFun∙ 52 parameter z) (0ₕ∙ 52)) (λ where
      (inl p) → cong (coHomFun∙ 52 parameter) p ∙ pres1 (snd (coHomHom∙ 52 parameter))
      (inr p) → cong (coHomFun∙ 52 parameter) p
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl) ∙ J.fifth) (Letters.Degree52.all z)

    onto : isSurjective (coHomHom∙ {G = ℤ/2} 52 r)
    onto = L.onto λ z e → N.mono ProbeCharacterInputs.low z
      (Z.mono (Q.At.inject 53 7 refl (28 , refl) K₀.mono53) _
        (Exact.Functor.compose ℤ/2 53 A.to-X Actual.q z ∙ e))

    split : (z : fst (H A.D 52)) → coHomFun∙ 52 r z ≡ coHomFun∙ 52 to-U (coHomFun∙ 52 D.l z)
    split z = cong (coHomFun∙ 52 r) (D.combine z) ∙ pres· (snd (coHomHom∙ 52 r)) _ _
      ∙ cong₂ _+ₕ∙_ (F.compose r D.p (coHomFun∙ 52 D.l z))
        (F.compose r D.q (coHomFun∙ 52 D.r z) ∙ F.homotopy (D.q ∘∙ r) parameter (λ _ → refl) _
          ∙ drop (coHomFun∙ 52 D.r z))
      ∙ AbGroupStr.+IdR (snd (H W 52)) _

abstract
  cover : isSurjective (coHomHom∙ {G = ℤ/2} 52 to-U)
  cover x = T.map (λ { (z , p) → coHomFun∙ 52 D.l z , sym (split z) ∙ p }) (onto x)

  mono : isInjective (coHomHom∙ {G = ℤ/2} 52 restrict)
  mono z e = T.rec (squash₂ z (0ₕ∙ 52)) (λ { (v , p , _) →
    sym (F.homotopy parameter K₂.right (λ _ → refl) v ∙ p) ∙ drop v }) (K₂.kernel z e)
