{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeCohomologyEvaluation where

-- Evaluation through the actual relative-to-cofiber comparison agrees
-- with evaluation on the actual EM layer.  Consequently the actual
-- relative group evaluates isomorphically on the coordinate cohomology
-- classes of the cofiber itself, with its specified cone paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopShiftNaturality
open import HopfInvariantOne.Geometry.FiberSequence
open import HopfInvariantOne.Geometry.FiniteEMTower
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as FC
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates as Coordinates

private
  variable
    ℓ : Level

module Relative {X P : Pointed ℓ} (q : X →∙ P) where
  module E = FC.Evaluation q
  module F = FiberSequence q

  relative-to-layer : (n : ℕ)
    → AbGroupHom (πAb n (fiber∙ E.fiber-inclusion)) (πAb (suc n) E.layer)
  relative-to-layer n = compGroupHom (πAbMap n E.relative-loop)
    (GroupEquiv→GroupHom (homotopy-loop-shift-one n E.layer))

  relative-to-target : (n : ℕ)
    → AbGroupEquiv (πAb n (fiber∙ E.fiber-inclusion)) (πAb (suc n) P)
  relative-to-target n = compGroupEquiv (πIso F.canonical-fiber-equivalence (suc n))
    (homotopy-loop-shift-one n P)

  relative-to-target-computation : (n : ℕ) (x : πAb n (fiber∙ E.fiber-inclusion) .fst)
    → πAbMap (suc n) E.evaluation .fst (relative-to-layer n .fst x)
      ≡ relative-to-target n .fst .fst x
  relative-to-target-computation n x =
    sym (loop-shift-natural-point n E.evaluation (πAbMap n E.relative-loop .fst x))
    ∙ cong (homotopy-loop-shift-one n P .fst .fst)
      (sym (πAbMap-compose-point n (Ω→ E.evaluation) E.relative-loop x))
    ∙ cong (λ h → homotopy-loop-shift-one n P .fst .fst (πAbMap n h .fst x)) E.evaluation-square

  relative-to-target-hom : (n : ℕ)
    → compGroupHom (relative-to-layer n) (πAbMap (suc n) E.evaluation)
      ≡ GroupEquiv→GroupHom (relative-to-target n)
  relative-to-target-hom n = GroupHom≡ (funExt (relative-to-target-computation n))

  evaluate-cofiber-class : (G : AbGroup ℓ) (n : ℕ) (u : coHomRed (3 + n) G P)
    (x : πAb n (fiber∙ E.fiber-inclusion) .fst)
    → Eval.Evaluation.evaluate G (suc n) (coHomFun∙ (3 + n) E.evaluation u) .fst
        (relative-to-layer n .fst x)
      ≡ Eval.Evaluation.evaluate G (suc n) u .fst (relative-to-target n .fst .fst x)
  evaluate-cofiber-class G n u x =
    cong (λ h → h .fst (relative-to-layer n .fst x))
      (Eval.Evaluation.evaluate-natural G (suc n) E.evaluation u)
    ∙ cong (Eval.Evaluation.evaluate G (suc n) u .fst) (relative-to-target-computation n x)

module FiniteStage {X : Pointed₀} {L : EMCoordinates} (observations : Observations X L) where
  module S = Stage observations
  module R = Relative S.q
  module P = Coordinates.Coordinates L
  module C = Coordinates.RelativeCoordinates observations
  module E (n : ℕ) = Eval.Evaluation ℤ/2 (suc n)

  cofiber-coordinate-class : (n : ℕ) (j : Fin (EMCoordinates.count L))
    → EMCoordinates.degree L j ≡ 3 + n → coHomRed (3 + n) ℤ/2 R.E.layer
  cofiber-coordinate-class n j degree = coHomFun∙ (3 + n) S.layer-evaluation (P.coordinate-class (suc n) j degree)

  evaluation-computation : (n : ℕ) (x : πAb n (fiber∙ S.projection) .fst)
    (j : Fin (EMCoordinates.count L)) (degree : EMCoordinates.degree L j ≡ 3 + n)
    → E.evaluate n (cofiber-coordinate-class n j degree) .fst (R.relative-to-layer n .fst x)
      ≡ C.relative-equivalence n .fst .fst x j degree
  evaluation-computation n x j degree =
    R.evaluate-cofiber-class ℤ/2 n (P.coordinate-class (suc n) j degree) x
    ∙ P.evaluation-is-coordinate (suc n) (S.layer-homotopy-equivalence n .fst .fst x) j degree

  relative-evaluation-hom : (n : ℕ)
    → AbGroupHom (πAb n (fiber∙ S.projection)) (P.matching-coefficients (suc n))
  relative-evaluation-hom n .fst x j degree =
    E.evaluate n (cofiber-coordinate-class n j degree) .fst (R.relative-to-layer n .fst x)
  relative-evaluation-hom n .snd = makeIsGroupHom λ x y → funExt λ j → funExt λ degree →
    IsGroupHom.pres· (compGroupHom (R.relative-to-layer n)
      (E.evaluate n (cofiber-coordinate-class n j degree)) .snd) x y

  relative-evaluation-equivalence : (n : ℕ)
    → AbGroupEquiv (πAb n (fiber∙ S.projection)) (P.matching-coefficients (suc n))
  relative-evaluation-equivalence n .fst = relative-evaluation-hom n .fst ,
    subst isEquiv (sym (funExt λ x → funExt λ j → funExt λ degree → evaluation-computation n x j degree))
      (C.relative-equivalence n .fst .snd)
  relative-evaluation-equivalence n .snd = relative-evaluation-hom n .snd
