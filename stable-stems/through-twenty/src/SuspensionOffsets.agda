{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspensionOffsets where

-- Compare a chain of suspensions with a chain split at any
-- intermediate sphere without reducing the composite on maps.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.Group.Base using (π')
open import SuspensionComposition using (S; raise; iterate)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import StableStems.Range using (module Stem)
open import IndexedSuspensions using (module Classes; module Maps)

abstract
  -- Split at a noninitial representative of a stable stem.
  later : (s k j : ℕ) (f : Stem.Representative s 0) →
    Maps.pack (Stem.index s (j + k)) (suc ((j + k) + s))
      (Stem.suspend s f (j + k)) ≡
    Maps.pack (j + Stem.index s k) (j + suc (k + s))
      (raise (Stem.index s k) (suc (k + s)) j (Stem.suspend s f k))
  later s k zero f = refl
  later s k (suc j) f = cong Maps.step (later s k j f)
