{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalCycleAmbientRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-square)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Lift
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.EvaluationBilinearity as Linear
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Continuation.RelativeAmbientEvaluation as Ambient

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (n : ℕ) where
  private
    module P = PointedArrow g using (Cofiber; quotient)
    module V = E.Evaluation ℤ/2 n using (evaluate; evaluate-natural)
    d = 2 + n
    H = coHomRed (suc d) ℤ/2 P.Cofiber
    q = coHomFun∙ {G = ℤ/2} (suc d) P.quotient
  module On (x : πAb n (fiber∙ g) .fst) (y : πAb n A .fst)
    (lifts : πAbMap n (Fiber.projection g) .fst x ≡ πAbMap n f .fst y) (ghost : Kills f d) where
    private
      module T = Ambient.At.On g n x
      vanish : T.Vanishes
      vanish z = cong (V.evaluate z .fst) lifts
        ∙ sym (cong (λ h → h .fst y) (V.evaluate-natural f z))
        ∙ cong (λ u → V.evaluate u .fst y) (ghost z) ∙ Linear.Pairing.evaluation-zero n y
    ambient : (u v : H) → q u ≡ q v →
      D.relative-evaluation n g u .fst x ≡ D.relative-evaluation n g v .fst x
    ambient = T.ambient vanish

module Strict {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (n : ℕ)
  (hom : isHomogeneous (fiber∙ f)) where
  private
    module L = Lift.At f g hom n
    module P = PointedArrow g using (Cofiber; quotient)
    pr = Fiber.projection L.strict
    base = Fiber.projection g
    square : f ∘∙ pr ≡ base ∘∙ L.read
    square = cong (f ∘∙_) (sym L.projection)
      ∙ sym (∘∙-assoc f (Fiber.projection L.h) (≃∙map L.change))
      ∙ cong (_∘∙ ≃∙map L.change) (sym (Fiber.pre-projection g f))
      ∙ ∘∙-assoc base (Fiber.pre-fiber g f) (≃∙map L.change)
  module On (x : πAb (suc n) (fiber∙ g) .fst) (y : πAb (suc n) (fiber∙ L.strict) .fst)
    (reads : πAbMap (suc n) L.read .fst y ≡ x) (ghost : Kills f (3 + n)) where
    private
      absy = πAbMap (suc n) pr .fst y
      lifts = sym (πAbMap-square (suc n) pr base L.read f square y
        ∙ cong (πAbMap (suc n) base .fst) reads)
    open At.On f g (suc n) x absy lifts ghost public using (ambient)
