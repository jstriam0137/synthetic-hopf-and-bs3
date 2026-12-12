{-# OPTIONS --safe --cubical --guardedness #-}
module SecondStem where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import StableSecond as Proof

second-stem : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (π'Gr (5 + k) (S₊∙ (4 + k)))
second-stem = Proof.second-stem

second-stem-at-one : (k : ℕ) →
  fst (fst (second-stem k)) (1 , tt) ≡ ST.∣ Proof.eta-square-map k ∣₂
second-stem-at-one = Proof.second-stem-at-one
