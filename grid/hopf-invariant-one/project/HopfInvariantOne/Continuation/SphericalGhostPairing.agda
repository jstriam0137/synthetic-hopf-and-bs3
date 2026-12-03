{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalGhostPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.SphericalSmashRightRestriction as Restrict
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as EM

module At {A B C T : Pointed₀} (f : B →∙ C) (μ : A ⋀∙ C →∙ T)
  (p q : ℕ) (kills : Kills f (2 + q)) where
  private
    k = (2 + p) + q
    module E = EM.Evaluation ℤ/2 k using (evaluate; evaluate-natural)
    module U = Pair.Universal A C p q using (universal; evaluates)
  module On (x : πAb p A .fst) (v : πAb q B .fst) where
    private y = πAbMap q f .fst v
    abstract
      zero : (u : coHomRed (2 + k) ℤ/2 T) →
        E.evaluate {X = T} u .fst (Pair.Smash.pairing {A = A} {B = C} {C = T} p q μ x y) ≡ fzero
      zero u = cong (E.evaluate {X = T} u .fst) (sym (U.evaluates {C = T} μ x y))
        ∙ sym (cong (λ h → h .fst (U.universal x y)) (E.evaluate-natural {X = A ⋀∙ C} {Y = T} μ u))
        ∙ Restrict.At.zero {B = B} {C = C} f A p q kills x v (coHomFun∙ {G = ℤ/2} (2 + k) μ u)
