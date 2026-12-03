{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.HomotopyBoundaryDetection where

-- Compose exactness with the equality between the LES forward map and
-- the ordinary induced homomorphism before instantiating the dimension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Relation.Nullary using (¬_)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap; module FiberLES)

module At {ℓ : Level} {A B : Pointed ℓ} (f : A →∙ B) (n : ℕ) where
  private module P = FiberLES f using (F; boundary; forward; kernel-boundary; forward-is-actual-map)
  abstract
    nonzero : (x : πAb (suc n) B .fst) → ¬ isInIm (πAbMap (suc n) f) x
      → ¬ (P.boundary n .fst x ≡ AbGroupStr.0g (πAb n P.F .snd))
    nonzero x nz eq = nz (subst (λ h → isInIm h x) (P.forward-is-actual-map (suc n)) (P.kernel-boundary n x eq))
