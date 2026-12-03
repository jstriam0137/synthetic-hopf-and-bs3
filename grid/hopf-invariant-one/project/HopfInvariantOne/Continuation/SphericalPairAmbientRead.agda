{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalPairAmbientRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Continuation.SphericalSmashAmbientRead as Ambient
import HopfInvariantOne.Continuation.SphericalSmashPairNaturality as Pair

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (X : Pointed₀) (p q : ℕ)
  (x : πAb p X .fst) (y : πAb q (fiber∙ g) .fst) (v : πAb q A .fst)
  (lifted : πAbMap q (Fiber.projection g) .fst y ≡ πAbMap q f .fst v) (ghost : Kills f (2 + q)) where
  private
    P = 2 + p
    s = p + (3 + q)
    d = 2 + s
    Y = PointedArrow.Cofiber g
    ε = PointedArrow.quotient g
    r = D.relative-to-cofiber q g .fst y
    module S (k : ℕ) = Reps.At {ℓ-zero} k
    module M = Mixed.At p (suc q) X Y
    module V = E.Evaluation ℤ/2 s
    module H = Ambient.At f g q P y v lifted ghost
    W = X ⋀∙ Y
    T : (u w : coHomRed d ℤ/2 W) → Type₀
    T u w = coHomFun∙ d (idfun∙ X ⋀→∙ ε) u ≡ coHomFun∙ d (idfun∙ X ⋀→∙ ε) w
  module Along (a : S.A p →∙ X) (b : S.A (suc q) →∙ Y) (rep : S.cl (suc q) b ≡ r) where
    private
      module Vg = Pair.At.Pull a ε ℤ/2 d
      module Vb = Pair.At.Pull a b ℤ/2 d
      F = coHomFun∙ {G = ℤ/2} d (a ⋀→∙ idfun∙ Y)
      C₀ = coHomFun∙ {G = ℤ/2} d (a ⋀→∙ idfun∙ C)
    abstract
      same : (u w : coHomRed d ℤ/2 W) → T u w →
        coHomFun∙ d (a ⋀→∙ b) u ≡ coHomFun∙ d (a ⋀→∙ b) w
      same u w e = sym (Vb.left-first u) ∙ H.Along.pulls b rep (F u) (F w)
        (Vg.left-first u ∙ sym (Vg.right-first u) ∙ cong C₀ e ∙ Vg.right-first w ∙ sym (Vg.left-first w))
        ∙ Vb.left-first w
  abstract
    agrees : (u w : coHomRed d ℤ/2 W) → T u w →
      V.evaluate u .fst (M.loop-product x r) ≡ V.evaluate w .fst (M.loop-product x r)
    agrees u w e = PT.rec prop (λ { (a , ax) → PT.rec prop (λ { (b , by) →
        cong (V.evaluate u .fst) (sym (cong₂ M.loop-product ax by))
        ∙ Pair.Spheres.agrees p (suc q) a b u w (Along.same a b by u w e)
        ∙ cong (V.evaluate w .fst) (cong₂ M.loop-product ax by) }) (S.representative (suc q) Y r) })
      (S.representative p X x)
      where
      prop : isProp (V.evaluate u .fst (M.loop-product x r) ≡ V.evaluate w .fst (M.loop-product x r))
      prop = AbGroupStr.is-set (ℤ/2 .snd) (V.evaluate u .fst (M.loop-product x r)) (V.evaluate w .fst (M.loop-product x r))
