{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SecondarySphericalTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-square)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Interval
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.SphericalBoundaryEvaluation as Boundary

module At (tower : TowerSix ℓ-zero) (n : ℕ) where
  private module T = TowerSix tower
  module Strict (hom : isHomogeneous (fiber∙ T.i₂)) where
    private
      module S = Interval.At T.i₂ T.i₁ hom (suc n) using (strict; change; read; projection; h)
      module W = Shift.Window.Differential tower n using (module SH; module TH; layer-cycle; d2; d2-compute)
      module C = PointedArrow T.i₃ using (Cofiber; quotient)
      module V = E.Evaluation ℤ/2 (2 + n) using (evaluate)
      a = 2 + n
      d = 4 + n
      pr = Fiber.projection S.strict
      bottom = Fiber.projection T.i₁
      square : T.i₂ ∘∙ pr ≡ bottom ∘∙ S.read
      square = cong (T.i₂ ∘∙_) (sym S.projection)
        ∙ sym (∘∙-assoc T.i₂ (Fiber.projection S.h) (≃∙map S.change))
        ∙ cong (_∘∙ ≃∙map S.change) (sym (Fiber.pre-projection T.i₁ T.i₂))
        ∙ ∘∙-assoc bottom (Fiber.pre-fiber T.i₁ T.i₂) (≃∙map S.change)
    module On (x : πAb a (fiber∙ S.strict) .fst) where
      absolute = πAbMap a pr .fst x
      cycle = W.layer-cycle absolute
      abstract
        represents : (s : W.SH.Cycles .fst) → πAbMap a S.read .fst x ≡ s .fst →
          W.d2 (W.SH.class s) ≡ W.TH.class cycle
        represents s read = W.d2-compute s absolute
          (πAbMap-square a pr bottom S.read T.i₂ square x ∙ cong (πAbMap a bottom .fst) read)
      module Test (v : coHomRed d ℤ/2 T.X₃) where
        Tests = Σ[ u ∈ coHomRed d ℤ/2 C.Cofiber ]
          ((coHomFun∙ d C.quotient u ≡ v) ×
           (D.relative-evaluation (suc n) T.i₃ u .fst (cycle .fst) ≡ V.evaluate v .fst absolute))
        abstract
          extend : Kills T.i₃ d → PT.∥ Tests ∥₁
          extend kill = PT.map (λ { (u , e) → u , e ,
            Boundary.At.evaluates T.i₃ (suc n) u absolute ∙ cong (λ z → V.evaluate z .fst absolute) e })
            (Exact.Exact.zero-restriction-surjective-quotient T.i₃ ℤ/2 d kill v)
