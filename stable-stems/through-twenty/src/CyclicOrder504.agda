{-# OPTIONS --safe --cubical --guardedness #-}
module CyclicOrder504 where

-- The marked generator of the eleventh stem survives multiplication by 252.

open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)

module At {Y : Group₀} (e : GroupEquiv (ℤGroup/ 504) Y) where
  module K = Chart 503 Y e
  abstract
    full : ¬ Period 252 Y K.generator
    full t = snotz (K.detect 252 t)
