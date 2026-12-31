{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module HigherBinary where

-- Exact primary decompositions, with upper bounds on the primary
-- factors. These statements do not identify their invariant factors.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import StemThree.FiniteFamilyBound using (Bound)
open import StableStems.Range using (module Stem)
open import ReadPrimary using (Primary)
import ThroughTwenty as T
import PrimaryRange

module Stem16 where
  module A = PrimaryRange.From 16 28 3 T.count16
  open A public using (estimate; quotient; halves; Q; K; L; D)
  open A.Complete (T.reduced 15 (3 , refl)) public

  abstract
    upper : (k : ℕ) → Bound 8 (Σ[ x ∈ fst (Stem.G 16 k) ] Primary (Stem.G 16 k) x)
    upper = Sphere.primary-bound

module Stem17 where
  module A = PrimaryRange.From 17 27 7 T.count17
  open A public using (estimate; quotient; halves; Q; K; L; D)
  open A.Complete (T.reduced 16 (2 , refl)) public

  abstract
    upper : (k : ℕ) → Bound 128 (Σ[ x ∈ fst (Stem.G 17 k) ] Primary (Stem.G 17 k) x)
    upper = Sphere.primary-bound

module Stem18 where
  module A = PrimaryRange.From 18 26 6 T.count18
  open A public using (estimate; quotient; halves; Q; K; L; D)
  open A.Complete (T.reduced 17 (1 , refl)) public

  abstract
    upper : (k : ℕ) → Bound 64 (Σ[ x ∈ fst (Stem.G 18 k) ] Primary (Stem.G 18 k) x)
    upper = Sphere.primary-bound

module Stem19 where
  module A = PrimaryRange.From 19 25 4 T.count19
  open A public using (estimate; quotient; halves; Q; K; L; D)
  open A.Complete (T.reduced 18 (0 , refl)) public

  abstract
    upper : (k : ℕ) → Bound 16 (Σ[ x ∈ fst (Stem.G 19 k) ] Primary (Stem.G 19 k) x)
    upper = Sphere.primary-bound

module Stem20 where
  module A = PrimaryRange.From 20 24 3 T.count20
  open A public using (estimate; quotient; halves; Q)
