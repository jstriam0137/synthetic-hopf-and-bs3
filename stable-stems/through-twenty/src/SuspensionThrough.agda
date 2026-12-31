{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspensionThrough where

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
  split : (m d k j : ℕ) (x : π' (suc m) (S d)) →
    Classes.pack ((j + k) + m) ((j + k) + d) (fst (iterate m d (j + k)) x) ≡
      Classes.pack (j + (k + m)) (j + (k + d))
        (fst (iterate (k + m) (k + d) j) (fst (iterate m d k) x))
  split m d k zero x = refl
  split m d k (suc j) x = cong Classes.step (split m d k j x)

  -- A representative with a specified desuspension, such as a
  -- suspended Hopf map, can start the chain one sphere earlier.
  from-below : (s k : ℕ) (f : S (s + s) →∙ S s) →
    Maps.pack (Stem.index s k) (suc (k + s)) (Stem.suspend s (suspMap (s + s) f) k) ≡
      Maps.pack (suc k + (s + s)) (suc k + s) (raise (s + s) s (suc k) f)
  from-below s zero f = refl
  from-below s (suc k) f = cong Maps.step (from-below s k f)
