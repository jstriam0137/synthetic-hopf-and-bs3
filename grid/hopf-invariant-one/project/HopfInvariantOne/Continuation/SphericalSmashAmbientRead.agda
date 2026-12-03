{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSmashAmbientRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Continuation.SphericalSmashDescent as Smash
import HopfInvariantOne.Continuation.SphericalRightCycleRead as Cycle
import HopfInvariantOne.Continuation.SphericalCycleAmbientRead as Ambient
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (k p : ℕ)
  (x : πAb k (fiber∙ g) .fst) (z : πAb k A .fst)
  (lifted : πAbMap k (Fiber.projection g) .fst x ≡ πAbMap k f .fst z) (ghost : Kills f (2 + k)) where
  private
    S = S₊∙ p
    Q = PointedArrow.Cofiber g
    q = 3 + k
    d = p + q
    T = S₊∙ q
    ε = PointedArrow.quotient g
    module Right = Slant.At S p q
    module R = Ambient.At.On f g k x z lifted ghost
    module N = Reps.At {ℓ-zero} (suc k)
    H : Pointed₀ → Type₀
    H K = coHomRed q ℤ/2 K
    axis : {Y Z : Pointed₀} → (Y →∙ Z) → S ⋀∙ Y →∙ S ⋀∙ Z
    axis h = idfun∙ S ⋀→∙ h
  module Along (y : T →∙ Q) (rep : N.cl y ≡ D.relative-to-cofiber k g .fst x) where
    private
      module V = Cycle.At.Along g k x y rep
      module M = Smash.At ε y p q
      accepted : (u v : H Q) → coHomFun∙ q ε u ≡ coHomFun∙ q ε v → coHomFun∙ q y u ≡ coHomFun∙ q y v
      accepted u v h = V.detects u v (R.ambient u v h)
    abstract
      pulls : (u v : coHomRed d ℤ/2 (S ⋀∙ Q)) → coHomFun∙ d (axis ε) u ≡ coHomFun∙ d (axis ε) v →
        coHomFun∙ d (axis y) u ≡ coHomFun∙ d (axis y) v
      pulls = M.descent accepted
      slants : (u v : coHomRed d ℤ/2 (S ⋀∙ Q)) → coHomFun∙ d (axis ε) u ≡ coHomFun∙ d (axis ε) v →
        Right.Along.slant y u ≡ Right.Along.slant y v
      slants u v h = cong Right.read (pulls u v h)
