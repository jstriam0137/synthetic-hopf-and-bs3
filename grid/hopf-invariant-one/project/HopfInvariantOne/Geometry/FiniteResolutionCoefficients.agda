{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteResolutionCoefficients where

-- An actual finite coordinate-stage realization of prescribed additive
-- Steenrod boundary expressions has the dual augmentation differential
-- on its actual relative homotopy coordinates.  The cohomological cycle
-- condition constructs the stage; the differential formula is derived.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (reduced-degree-map-natural)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation as Expressions
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.RelativeCohomologyEvaluation as Relative
import HopfInvariantOne.Geometry.FiniteLayerEvaluationDuality as Duality
import HopfInvariantOne.Geometry.FiniteEMGeneratorRealization as Realize
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Layer

module StageExpressions {X : Pointed₀} {L : EMCoordinates} (observations : Observations X L) where
  module S = Stage observations
  module R = Relative.FiniteStage observations
  module E = Expressions.Expressions (Fin (EMCoordinates.count L)) (EMCoordinates.degree L)
  module T = E.T

  generators : T.Generators (CohomologySquares R.R.E.layer)
  generators j = coHomFun∙ (EMCoordinates.degree L j) S.layer-evaluation ST.∣ R.P.coordinate-map j ∣₂

  generator-degree : (n : ℕ) (j : Fin (EMCoordinates.count L))
    (p : EMCoordinates.degree L j ≡ 3 + n)
    → reduced-degree-map p (generators j) ≡ R.cofiber-coordinate-class n j p
  generator-degree n j p =
    sym (reduced-degree-map-natural p S.layer-evaluation ST.∣ R.P.coordinate-map j ∣₂)

  relative-expression-coefficients : (n : ℕ) (x : πAb n (fiber∙ S.projection) .fst)
    {d : ℕ} (t : T.Term d) (p : d ≡ 3 + n)
    → Eval.Evaluation.evaluate ℤ/2 (suc n)
        (reduced-degree-map p (T.evaluate (CohomologySquares R.R.E.layer) generators t)) .fst
        (R.R.relative-to-layer n .fst x)
      ≡ E.augmentation (3 + n) (R.C.relative-equivalence n .fst .fst x) t p
  relative-expression-coefficients n x t p = A.expression-evaluation t p
    ∙ cong (λ values → E.augmentation (3 + n) values t p)
      (funExt λ j → funExt λ degree →
        cong (λ u → Eval.Evaluation.evaluate ℤ/2 (suc n) u .fst (R.R.relative-to-layer n .fst x))
          (generator-degree n j degree)
        ∙ R.evaluation-computation n x j degree)
    where
    module A = E.Actual (suc n) generators (R.R.relative-to-layer n .fst x)

layer-differential-degree : {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C)
  {d e : ℕ} (p : d ≡ e) (u : coHomRed d ℤ/2 (PointedArrow.Cofiber f))
  → Layer.Differential.differential f g ℤ/2 e .fst (reduced-degree-map p u)
    ≡ reduced-degree-map (cong suc p) (Layer.Differential.differential f g ℤ/2 d .fst u)
layer-differential-degree f g {d} = J
  (λ e p → (u : coHomRed d ℤ/2 (PointedArrow.Cofiber f))
    → Layer.Differential.differential f g ℤ/2 e .fst (reduced-degree-map p u)
      ≡ reduced-degree-map (cong suc p) (Layer.Differential.differential f g ℤ/2 d .fst u))
  (λ u → cong (Layer.Differential.differential f g ℤ/2 d .fst)
      (Expressions.DegreeTransport.degree-refl u)
    ∙ sym (Expressions.DegreeTransport.degree-refl _))

module BoundaryExpressions {X : Pointed₀} {L₀ : EMCoordinates}
  (observations₀ : Observations X L₀) (L₁ : EMCoordinates)
  (words : (j : Fin (EMCoordinates.count L₁))
    → StageExpressions.T.Term observations₀ (suc (EMCoordinates.degree L₁ j))) where
  module S₀ = Stage observations₀
  module Source = StageExpressions observations₀

  boundaries : (j : Fin (EMCoordinates.count L₁))
    → coHomRed (suc (EMCoordinates.degree L₁ j)) ℤ/2 Source.R.R.E.layer
  boundaries j = Source.T.evaluate (CohomologySquares Source.R.R.E.layer) Source.generators (words j)

  module Cycles
    (cycles : (j : Fin (EMCoordinates.count L₁))
      → coHomFun∙ (suc (EMCoordinates.degree L₁ j)) (PointedArrow.quotient S₀.projection) (boundaries j)
        ≡ 0ₕ∙ (suc (EMCoordinates.degree L₁ j))) where
    module R = Realize.GeneratorStep S₀.projection L₁ boundaries cycles

    module Chosen (realization : R.RealizationData) where
      module G = R.Chosen realization
      module Target = StageExpressions G.observations
      module D = Duality.TwoStages.Next observations₀ G.observations

      differential-is-augmentation : (n : ℕ)
        (x : πAb (suc n) (fiber∙ S₀.projection) .fst)
        (j : Fin (EMCoordinates.count L₁)) (p : EMCoordinates.degree L₁ j ≡ 3 + n)
        → Target.R.C.relative-equivalence n .fst .fst (D.D.relative-first-differential n .fst x) j p
          ≡ Source.E.augmentation (4 + n) (Source.R.C.relative-equivalence (suc n) .fst .fst x)
              (words j) (cong suc p)
      differential-is-augmentation n x j p = sym (D.coordinate-differential n x j p)
        ∙ cong (λ u → Eval.Evaluation.evaluate ℤ/2 (2 + n) u .fst
            (Source.R.R.relative-to-layer (suc n) .fst x))
          (cong (D.D.H.differential (3 + n) .fst) (sym (Target.generator-degree n j p))
            ∙ layer-differential-degree G.S.projection S₀.projection p (G.layer-generator j)
            ∙ cong (reduced-degree-map (cong suc p)) (G.differential-on-generator j))
        ∙ Source.relative-expression-coefficients (suc n) x (words j) (cong suc p)
