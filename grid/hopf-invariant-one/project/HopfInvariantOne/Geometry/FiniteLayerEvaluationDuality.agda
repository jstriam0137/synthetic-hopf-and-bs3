{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteLayerEvaluationDuality where

-- The generic-arrow relative comparison agrees with the specified
-- fiber-stage comparison, including the explicit cone-path association.
-- Thus the actual first differential's coordinate entries are evaluations
-- of the actual cohomology differential of the coordinate classes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.RelativeCohomologyEvaluation as RC
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval

module StageAgreement {X : Pointed₀} {L : EMCoordinates} (observations : Observations X L) where
  module S = Stage observations
  module R = RC.Relative S.q
  module E = RC.FiniteStage observations
  module G = CG.Cogap S.projection

  relative-loop-agrees : G.relative-loop ≡ R.E.relative-loop
  relative-loop-agrees = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ { (a , p) →
      cong (push a ∙_) (cong (cong inr p ∙_)
        (sym (lUnit (sym (push (pt S.next))))))
      ∙ assoc (push a) (cong inr p) (sym (push (pt S.next))) })

  relative-comparison-agrees : (n : ℕ)
    → Dual.relative-to-cofiber n S.projection ≡ R.relative-to-layer n
  relative-comparison-agrees n = GroupHom≡ (funExt λ x →
    cong (homotopy-loop-shift-one n R.E.layer .fst .fst)
      (cong (λ h → πAbMap n h .fst x) relative-loop-agrees))

  evaluation-agrees : (n : ℕ) (u : coHomRed (3 + n) ℤ/2 R.E.layer)
    (x : πAb n (fiber∙ S.projection) .fst)
    → Dual.relative-evaluation n S.projection u .fst x
      ≡ Eval.Evaluation.evaluate ℤ/2 (suc n) u .fst (R.relative-to-layer n .fst x)
  evaluation-agrees n u x = cong (Eval.Evaluation.evaluate ℤ/2 (suc n) u .fst)
    (cong (λ h → h .fst x) (relative-comparison-agrees n))

  generic-coordinate-evaluation : (n : ℕ)
    → AbGroupHom (πAb n (fiber∙ S.projection)) (E.P.matching-coefficients (suc n))
  generic-coordinate-evaluation n .fst x j degree =
    Dual.relative-evaluation n S.projection (E.cofiber-coordinate-class n j degree) .fst x
  generic-coordinate-evaluation n .snd = makeIsGroupHom λ x y → funExt λ j → funExt λ degree →
    IsGroupHom.pres· (Dual.relative-evaluation n S.projection (E.cofiber-coordinate-class n j degree) .snd) x y

  generic-coordinate-equivalence : (n : ℕ)
    → AbGroupEquiv (πAb n (fiber∙ S.projection)) (E.P.matching-coefficients (suc n))
  generic-coordinate-equivalence n .fst = generic-coordinate-evaluation n .fst ,
    subst isEquiv (sym (funExt λ x → funExt λ j → funExt λ degree →
      evaluation-agrees n (E.cofiber-coordinate-class n j degree) x))
      (E.relative-evaluation-equivalence n .fst .snd)
  generic-coordinate-equivalence n .snd = generic-coordinate-evaluation n .snd

module TwoStages {X : Pointed₀} {L₀ L₁ : EMCoordinates}
  (observations₀ : Observations X L₀) where
  module S₀ = Stage observations₀

  module Next (observations₁ : Observations S₀.next L₁) where
    module S₁ = Stage observations₁
    module A₀ = StageAgreement observations₀
    module A₁ = StageAgreement observations₁
    module D = Dual.Duality S₁.projection S₀.projection

    coordinate-differential : (n : ℕ) (x : πAb (suc n) (fiber∙ S₀.projection) .fst)
      (j : Fin (EMCoordinates.count L₁)) (degree : EMCoordinates.degree L₁ j ≡ 3 + n)
      → Eval.Evaluation.evaluate ℤ/2 (2 + n)
          (D.H.differential (3 + n) .fst (A₁.E.cofiber-coordinate-class n j degree)) .fst
          (A₀.R.relative-to-layer (suc n) .fst x)
        ≡ A₁.E.C.relative-equivalence n .fst .fst (D.relative-first-differential n .fst x) j degree
    coordinate-differential n x j degree =
      sym (A₀.evaluation-agrees (suc n)
        (D.H.differential (3 + n) .fst (A₁.E.cofiber-coordinate-class n j degree)) x)
      ∙ D.differential-evaluation-duality n (A₁.E.cofiber-coordinate-class n j degree) x
      ∙ A₁.evaluation-agrees n (A₁.E.cofiber-coordinate-class n j degree) (D.relative-first-differential n .fst x)
      ∙ A₁.E.evaluation-computation n (D.relative-first-differential n .fst x) j degree
