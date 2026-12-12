{-# OPTIONS --safe --cubical --guardedness #-}
module GeneratorClient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import CayleyDicksonPointedProjection using (projection-pointed)
open import MixedCayleyDicksonGenerator using (eight-nonzero; equivalence; at-one)

-- State the tests using the pointed map directly, without a generator alias.
check-eight : ¬ (pos 8 ℤ[ π'Gr 7 (S₊∙ 5) ]· ∣ suspMap 6 projection-pointed ∣₂ ≡ 1π' 8)
check-eight = eight-nonzero

check-equiv : GroupEquiv (ℤGroup/ 24) (π'Gr 7 (S₊∙ 5))
check-equiv = equivalence

check-one : fst (fst check-equiv) (1 , tt) ≡ ∣ suspMap 6 projection-pointed ∣₂
check-one = at-one
