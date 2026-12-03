{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalAxisIncoming where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.EvaluationBilinearity as Linear
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Continuation.SphericalCycleAmbientRead as Ambient
import HopfInvariantOne.Continuation.SphericalRightCycleRead as Sphere

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (k : ℕ)
  (x : πAb k (fiber∙ g) .fst) (z : πAb k A .fst)
  (lifted : πAbMap k (Fiber.projection g) .fst x ≡ πAbMap k f .fst z) (ghost : Kills f (2 + k)) where
  private
    Q = PointedArrow.Cofiber g
    q = 3 + k
    module N = Reps.At {ℓ-zero} (suc k)
    module R = Ambient.At.On f g k x z lifted ghost
    module G = Geo.Differential f g ℤ/2 (2 + k)
    module T = Gen.Top q
    cl = D.relative-to-cofiber k g .fst x
    aug = coHomHom∙ {G = ℤ/2} q (PointedArrow.quotient g)
  module Along (y : S₊∙ q →∙ Q) (rep : N.cl y ≡ cl) where
    private module U = Sphere.At.Along g k x y rep
    abstract
      cycle : (a : coHomRed (2 + k) ℤ/2 (PointedArrow.Cofiber f)) →
        T.read (coHomFun∙ q y (G.differential .fst a)) ≡ fzero
      cycle a = U.scalar v ∙ R.ambient v (0ₕ∙ q) (G.augmentation-zero a ∙ sym (IsGroupHom.pres1 (aug .snd)))
        ∙ Linear.Pairing.evaluation-zero (suc k) cl
        where
        v : coHomRed q ℤ/2 Q
        v = G.differential .fst a
