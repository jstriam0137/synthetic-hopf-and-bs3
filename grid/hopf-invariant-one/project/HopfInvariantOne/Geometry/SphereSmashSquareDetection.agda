{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereSmashSquareDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (LiftEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-suc)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Properties using (IsoSucSphereSusp; IsoSucSphereSusp∙')
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀CommIso)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀lIdEquiv∙)
import HopfInvariantOne.Geometry.SmashCongruence as Cong
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Cof
import HopfInvariantOne.Geometry.SmashCofiberConnecting as Connect
import HopfInvariantOne.Geometry.SuspendedSqWitness as W

module At (X : Pointed₀) (n i : ℕ) (p : i ≤ n) (w : W.Witness X n i p) where
  bound : (r : ℕ) → i ≤ r + n
  bound 0 = p
  bound (suc r) = ≤-suc (bound r)
  private
    base-e : S₊∙ 0 ⋀∙ X ≃∙ X
    base-e = compEquiv∙ (Cong.Construction.equivalence (LiftEquiv , refl) (idEquiv∙ X)) ⋀lIdEquiv∙
    step-e : (r : ℕ) → S₊∙ (suc r) ⋀∙ X ≃∙ Susp∙ (typ (S₊∙ r ⋀∙ X))
    step-e r = compEquiv∙ (Cong.Construction.equivalence (isoToEquiv (IsoSucSphereSusp r) , IsoSucSphereSusp∙' r) (idEquiv∙ X))
      (invEquiv∙ (Connect.SuspensionSmash.equivalence (S₊∙ r) X))
  abstract
    left : (r : ℕ) → W.Witness (S₊∙ r ⋀∙ X) (r + n) i (bound r)
    left 0 = W.pull base-e n i p w
    left (suc r) = W.pull (step-e r) (suc (r + n)) i (bound (suc r))
      (W.suspended (S₊∙ r ⋀∙ X) (r + n) i (bound r) (bound (suc r)) (left r))
    right : (r : ℕ) → W.Witness (X ⋀∙ S₊∙ r) (r + n) i (bound r)
    right r = W.pull (isoToEquiv ⋀CommIso , refl) (r + n) i (bound r) (left r)

module Arrow {A B : Pointed₀} (f : A →∙ B) (n i : ℕ) (p : i ≤ n) (w : W.Witness (cofib∙ (f .fst)) n i p) where
  private module D = At (cofib∙ (f .fst)) n i p w
  open D public using (bound)
  abstract
    left : (r : ℕ) → W.Witness (cofib∙ ((f ⋀→∙ idfun∙ (S₊∙ r)) .fst)) (r + n) i (bound r)
    left r = W.pull (Cof.Left.equivalence f (S₊∙ r)) (r + n) i (bound r) (D.right r)
    right : (r : ℕ) → W.Witness (cofib∙ ((idfun∙ (S₊∙ r) ⋀→∙ f) .fst)) (r + n) i (bound r)
    right r = W.pull (Cof.Right.equivalence (S₊∙ r) f) (r + n) i (bound r) (D.left r)
