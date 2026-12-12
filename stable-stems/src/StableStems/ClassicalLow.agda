{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.ClassicalLow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (idfun∙)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import SuspendedEtaChain using (η₃; η₃-nonzero; four-three-choice)
import TwoClassGroup
import StableStems.Range as Range

module Z = Range.Stem 0
module H = Range.Stem 1

-- The library's degree coordinate already marks the identity in each dimension.
degree : (k : ℕ) → GroupEquiv (Z.G k) ℤGroup
degree k = GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ (Z.index k))

identity-has-degree-one : (k : ℕ) →
  fst (fst (degree k)) ∣ idfun∙ (S₊∙ (Z.dimension k)) ∣₂ ≡ pos 1
identity-has-degree-one k = πₙ'Sⁿ≅ℤ-idfun∙ (Z.index k)

-- Use the same marked two-class argument as for η² and ν².
private module Base = TwoClassGroup.At (H.G 0) ∣ η₃ ∣₂ η₃-nonzero four-three-choice

first : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (H.G k)
first k = compGroupEquiv {F = ℤGroup/ 2} {G = H.G 0} {H = H.G k} Base.equivalence (H.stabilize k)

first-at-one : (k : ℕ) → fst (fst (first k)) (1 , tt) ≡ ∣ H.suspend η₃ k ∣₂
first-at-one k = cong (fst (fst (H.stabilize k))) Base.at-one ∙ H.on-representative η₃ k
