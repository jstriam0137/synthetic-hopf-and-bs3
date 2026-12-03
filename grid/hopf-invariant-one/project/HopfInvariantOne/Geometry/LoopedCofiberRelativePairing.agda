{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedCofiberRelativePairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Coh
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedCounitCohomologyNaturality as N
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as Map
import HopfInvariantOne.Geometry.RelativeCofiberSquareEvaluation as Pair
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Rel

module Target {A B : Pointed₀} (q : A →∙ B) (r d : ℕ) where
  private X = cofib∙ (L.loopArrow r q .fst)
  raw : coHomRed (r + d) ℤ/2 (cofib∙ (q .fst)) → coHomRed d ℤ/2 X
  raw x = Map.desuspend r d X .fst (coHomFun∙ (r + d) (L.omega r q) x)
  shifted : coHomRed (r + d) ℤ/2 (cofib∙ (q .fst)) → coHomRed d ℤ/2 (cofib∙ (Ω^→ r q .fst))
  shifted x = coHomFun∙ d (Map.Target.back q r) (raw x)

module Square {A B A' B' : Pointed₀} (p : A →∙ B) (q : A' →∙ B') (r : ℕ)
  (a : A →∙ (Ω^ r) A') (b : B →∙ (Ω^ r) B') (square : Ω^→ r q ∘∙ a ≡ b ∘∙ p) where
  private
    module M = Map.Square p q r a b square using (on-cofiber; into-coherent; pull)
    module P = Pair.At p (Ω^→ r q) a b (sym square) using (module S; module In)
  factor : (d : ℕ) (u : coHomRed (r + d) ℤ/2 (cofib∙ (q .fst))) →
    M.pull d .fst u ≡ coHomFun∙ d M.on-cofiber (Target.shifted q r d u)
  factor d u = cong (Map.desuspend r d (cofib∙ (p .fst)) .fst)
    (sym (Coh.Functor.compose ℤ/2 (r + d) (L.suspendArrow r M.into-coherent) (L.omega r q) u))
    ∙ sym (N.down-natural r d M.into-coherent (coHomFun∙ (r + d) (L.omega r q) u))
    ∙ sym (Coh.Functor.compose ℤ/2 d M.on-cofiber (Map.Target.back q r) (Target.raw q r d u))
  pairing : (n : ℕ) (x : πAb n (fiber∙ p) .fst) (u : coHomRed (r + (3 + n)) ℤ/2 (cofib∙ (q .fst))) →
    Rel.relative-evaluation n p (M.pull (3 + n) .fst u) .fst x ≡
    Rel.relative-evaluation n (Ω^→ r q) (Target.shifted q r (3 + n) u) .fst (πAbMap n P.S.T.on-fiber .fst x)
  pairing n x u = cong (λ z → Rel.relative-evaluation n p z .fst x) (factor (3 + n) u)
    ∙ P.In.pairing n x (Target.shifted q r (3 + n) u)
