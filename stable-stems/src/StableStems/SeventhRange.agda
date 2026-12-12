{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.SeventhRange where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StableStems.Range using (module Stem)
import BS3Seventh as BS³

module R = Stem 7

-- The first stable sphere is S⁹. BS³ supplies the octonionic fibration
-- used to construct the cyclic chart at that sphere.
seventh-stem : (k : ℕ) → GroupEquiv (ℤGroup/ 240) (R.G k)
seventh-stem k = compGroupEquiv {F = ℤGroup/ 240} {G = R.G 0} {H = R.G k}
  BS³.Calculation.sphere-nine (R.stabilize k)

-- Track the specific Hopf class separately from the generator of the chart.
projection : (k : ℕ) → R.Representative k
projection = R.suspend (suspMap 14 BS³.projection)

projection-stabilizes : (k : ℕ) →
  fst (fst (R.stabilize k)) ST.∣ suspMap 14 BS³.projection ∣₂ ≡ ST.∣ projection k ∣₂
projection-stabilizes = R.on-representative (suspMap 14 BS³.projection)
