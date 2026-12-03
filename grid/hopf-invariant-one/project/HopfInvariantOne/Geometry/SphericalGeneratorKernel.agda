{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphericalGeneratorKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (Ω→SphereMap)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMGeneratorRealization as Real
import HopfInvariantOne.Geometry.FiniteResolutionCoefficients as Words
import HopfInvariantOne.Geometry.FiniteLayerEvaluationDuality as Dual
import HopfInvariantOne.Geometry.EvaluationBilinearity as Bil
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.RelativeFirstDifferentialKernels as Kern

private module B = AbGroupStr (ℤ/2 .snd)

abstract
  spherical-zero : {X : Pointed₀} (n : ℕ) (v : coHomRed (2 + n) ℤ/2 X)
    → ((p : S₊∙ (2 + n) →∙ X) → coHomFun∙ (2 + n) p v ≡ 0ₕ∙ (2 + n))
    → (x : πAb n X .fst) → Eval.Evaluation.evaluate ℤ/2 n v .fst x ≡ fzero
  spherical-zero n v off = ST.elim (λ _ → isProp→isSet (B.is-set _ _)) λ α →
    Bil.Pairing.evaluation-as-sphere n v α ∙ cong (Bil.sphere-functional n) (off (Ω→SphereMap (2 + n) α))
    ∙ IsGroupHom.pres1 (Bil.sphere-functional-hom n .snd)

module At {X : Pointed₀} {L : EM.EMCoordinates} (obs : EM.Observations X L) (K : EM.EMCoordinates) where
  private module S = EM.Stage obs using (projection; next)
  private module C = Cof.PointedArrow S.projection using (quotient; Cofiber)
  module On (v : (j : Fin (EM.EMCoordinates.count K)) → coHomRed (suc (EM.EMCoordinates.degree K j)) ℤ/2 C.Cofiber)
    (restricted : (j : Fin (EM.EMCoordinates.count K))
      → coHomFun∙ _ C.quotient (v j) ≡ 0ₕ∙ _) where
    private module R = Real.GeneratorStep S.projection K v restricted using (RealizationData; module Chosen)
    module With (r : R.RealizationData) (n : ℕ) where
      private
        module T = R.Chosen r using (module S; layer-generator; differential-on-generator)
        module D = Dual.TwoStages.Next obs (r .fst) using (module D; module A₀; module A₁; coordinate-differential)
        module Gen = Words.StageExpressions (r .fst) using (generator-degree)
        module Q = Kern.At T.S.projection S.projection n using (pinned; module On)
        e = D.A₁.E.C.relative-equivalence n
      module Reads (off : (j : Fin (EM.EMCoordinates.count K)) (p : EM.EMCoordinates.degree K j ≡ 3 + n)
        (q : S₊∙ (4 + n) →∙ C.Cofiber) → coHomFun∙ (4 + n) q (reduced-degree-map (cong suc p) (v j)) ≡ 0ₕ∙ (4 + n)) where
        abstract
          differential-zero : (x : πAb (suc n) (fiber∙ S.projection) .fst) → isInKer Q.pinned x
          differential-zero x = Q.On.to-pinned x (isoFunInjective (equivToIso (e .fst)) _ _
            ((funExt λ j → funExt λ p → coefficient j p) ∙ sym (IsGroupHom.pres1 (e .snd))))
            where
            y : πAb (2 + n) C.Cofiber .fst
            y = D.A₀.R.relative-to-layer (suc n) .fst x
            coefficient : (j : Fin (EM.EMCoordinates.count K)) (p : EM.EMCoordinates.degree K j ≡ 3 + n) →
              e .fst .fst (D.D.relative-first-differential n .fst x) j p ≡ fzero
            coefficient j p = sym (D.coordinate-differential n x j p)
              ∙ cong (λ u → Eval.Evaluation.evaluate ℤ/2 (2 + n) u .fst y)
                (cong (D.D.H.differential (3 + n) .fst) (sym (Gen.generator-degree n j p))
                ∙ Words.layer-differential-degree T.S.projection S.projection p (T.layer-generator j)
                ∙ cong (reduced-degree-map (cong suc p)) (T.differential-on-generator j))
              ∙ spherical-zero {X = C.Cofiber} (2 + n) (reduced-degree-map (cong suc p) (v j)) (off j p) y
