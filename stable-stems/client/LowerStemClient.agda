{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module LowerStemClient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import SecondStem as Two
import StableSecond as Eta
import StableStems.Third as Three
import GeneratorClient as CayleyDickson

second : GroupEquiv (ℤGroup/ 2) (π'Gr 5 (S₊∙ 4))
second = Two.second-stem 0

one-is-eta-square : fst (fst second) (1 , tt) ≡ ∣ Eta.eta-square-map 0 ∣₂
one-is-eta-square = Two.second-stem-at-one 0

third : (k : ℕ) → GroupEquiv (ℤGroup/ 24) (Three.R.G k)
third = Three.third-stem

one-is-suspended-hopf : (k : ℕ) → fst (fst (third k)) (1 , tt) ≡ ∣ Three.generator k ∣₂
one-is-suspended-hopf = Three.third-stem-at-one

open CayleyDickson public using (check-eight; check-one)
