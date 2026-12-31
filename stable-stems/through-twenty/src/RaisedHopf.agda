{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RaisedHopf where

-- Propagate square witnesses using the actual pointed suspension
-- homomorphism, avoiding conversion between two long suspension towers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-suc)
open import Cubical.HITs.Pushout using (cofib∙)
open import SuspensionComposition using (S; raise)
open import SuspendedClasses using (normalize)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness; suspend-attachment)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Bottom
import HopfReader

module At (a b r : ℕ) (f : S a →∙ S b) (p : r ≤ suc b)
  (w : Witness (cofib∙ (fst f)) (suc b) r p) where
  bound : (k : ℕ) → r ≤ suc (k + b)
  bound zero = p
  bound (suc k) = ≤-suc (bound k)

  abstract
    persists : (k : ℕ) → Witness (cofib∙ (fst (raise a b k f))) (suc (k + b)) r (bound k)
    persists zero = w
    persists (suc k) = subst (λ u → Witness (cofib∙ (fst u)) (2 + (k + b)) r (bound (suc k)))
      (normalize (k + a) (raise a b k f))
      (suspend-attachment (fst (raise a b k f)) (suc (k + b)) r (bound k) (bound (suc k))
        (persists k))

    detects : (k : ℕ) → 2 + (k + b) ≤ 2 + (k + a) →
      HopfReader.At.Detects (2 + (k + b)) r (2 + (k + a)) (raise a b (suc k) f)
    detects k above = Bottom.At.detects (k + b) (suc (k + a)) r above (bound (suc k))
      (raise a b (suc k) f) (persists (suc k))
