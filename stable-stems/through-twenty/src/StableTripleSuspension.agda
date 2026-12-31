{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StableTripleSuspension where

-- All threefold suspensions within the stable range are onto.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)

module At (s k : ℕ) where
  private module V = Stem s
  e = compGroupEquiv (V.step k) (compGroupEquiv (V.step (suc k)) (V.step (suc (suc k))))
  abstract
    onto : isSurjective (GroupEquiv→GroupHom e)
    onto x = T.∣ invEq (fst e) x , secEq (fst e) x ∣₁
