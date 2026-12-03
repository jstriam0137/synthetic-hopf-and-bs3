{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.CofiberSphereProductEvaluation as Exterior
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Coefficient
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphericalLoopSmashCohomology as Read

-- The loop-defined universal smash product has the external cup-product
-- evaluation of the two sphere representatives, with both degrees displayed.
module At (p q : ℕ) (A B : Pointed₀) where
  private
    X = A ⋀∙ B
    k = (2 + p) + q
    s = p + (2 + q)
    d = 2 + s
    module P = Reps.At {ℓ-zero} p
    module Q = Reps.At {ℓ-zero} q
    module U = Pair.Universal A B p q using (universal)
    module E = Exterior.At p q A B using (product; computation; on-classes)
    module T (i : ℕ) = Eval.Evaluation ℤ/2 i using (evaluate)
    module C = Coefficient.At (2 + p) (2 + q) using (orientation)
    module R = RingStr (ℤ/2Ring .snd)
    module G = AbGroupStr (ℤ/2 .snd)
    F : ℕ → Type₀
    F n = πAb n X .fst
  degree : k ≡ s
  degree = solveℕ!
  loop-product : πAb p A .fst → πAb q B .fst → πAb s X .fst
  loop-product x y = subst F degree (U.universal x y)
  module On (f : P.A →∙ A) (g : Q.A →∙ B) where
    private
      ξ = U.universal (P.cl f) (Q.cl g)
      both = f ⋀→∙ g
      M = P.A ⋀∙ Q.A
      Test : (i : ℕ) → πAb i X .fst → Type₀
      Test i z = (o : Reps.At.A {ℓ-zero} i ≃∙ M) (u : coHomRed (2 + i) ℤ/2 X) →
        T.evaluate i u .fst z ≡ T.evaluate i u .fst (Reps.At.cl i (both ∘∙ ≃∙map o))
      test : Test k ξ
      test o = Read.At.With.Test.on-representatives p q o f g
      transport-degree : Path (Σ ℕ F) (k , ξ) (s , loop-product (P.cl f) (Q.cl g))
      transport-degree = ΣPathP (degree , subst-filler F degree ξ)
      cast : Test s (loop-product (P.cl f) (Q.cl g))
      cast = subst (λ (z : Σ ℕ F) → Test (z .fst) (z .snd)) transport-degree test
    agrees : (u : coHomRed d ℤ/2 X) → T.evaluate s u .fst (loop-product (P.cl f) (Q.cl g)) ≡ T.evaluate s u .fst (E.product (P.cl f) (Q.cl g))
    agrees u = cast C.orientation u ∙ cong (T.evaluate s u .fst) (sym (E.computation f g))
  abstract
    on-classes : (u : coHomRed (2 + p) ℤ/2 A) (v : coHomRed (2 + q) ℤ/2 B) (x : πAb p A .fst) (y : πAb q B .fst)
      → T.evaluate s (Cross.At.cross A B (2 + p) (2 + q) u v) .fst (loop-product x y)
        ≡ T.evaluate p u .fst x R.· T.evaluate q v .fst y
    on-classes u v x y = PT.rec (G.is-set _ _) (λ { (f , fx) → PT.rec (G.is-set _ _) (λ { (g , gy) →
      cong (T.evaluate s w .fst) (sym (cong₂ loop-product fx gy))
      ∙ On.agrees f g w ∙ cong (T.evaluate s w .fst) (cong₂ E.product fx gy) ∙ E.on-classes u v x y }) (Q.representative B y) }) (P.representative A x)
      where
      w : coHomRed d ℤ/2 X
      w = Cross.At.cross A B (2 + p) (2 + q) u v
