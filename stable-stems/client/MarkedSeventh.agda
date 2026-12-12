{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedSeventh where

-- The generator is the stabilized projection of the specified
-- BS³-induced octonionic fibration, at every stable sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.SeventhStem using (K; AtOne; OddTests; π₇ˢ; sphere≤7)
open import BS3Seventh public using (σ; projection; spherical)
open import BS3Seventh using (module Calculation)
open import BS3AtThree public using (at-three)
open import BS3AtFive public using (at-five)
import ProjectionConsequences as Consequences
import StableStems.SeventhRange as Range

tests : OddTests K σ
tests = at-three , at-five

generator : AtOne K σ
generator = Calculation.at-projection tests

seventh : GroupEquiv (ℤGroup/ 240) (π₇ˢ sphere≤7)
seventh = fst generator

image-of-one : fst (fst seventh) (1 , tt) ≡ σ
image-of-one = snd generator

open Consequences.For generator public using (order; extensions; loop-generator; at-nine; at-sphere; module Odd)

seventh-stem : (k : ℕ) → GroupEquiv (ℤGroup/ 240) (Range.R.G k)
seventh-stem k = fst (at-sphere k)

seventh-stem-at-one : (k : ℕ) →
  fst (fst (seventh-stem k)) (1 , tt) ≡ ST.∣ Range.projection k ∣₂
seventh-stem-at-one k = snd (at-sphere k)
