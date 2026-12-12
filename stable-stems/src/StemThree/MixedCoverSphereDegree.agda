{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.MixedCoverSphereDegree where

-- Keep the sphere cohomology coordinate opaque before specializing its
-- dimension. This is the pinned coordinate, with its exact readback law.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ; HⁿSⁿ-gen)

opaque
  degree : (n : ℕ) → GroupIso (coHomGr (suc n) (S₊ (suc n))) ℤGroup
  degree = Hⁿ-Sⁿ≅ℤ

  generator-unit : (n : ℕ) →
    Iso.fun (fst (degree n)) ST.∣ Tr.∣_∣ₕ ∣₂ ≡ pos 1
  generator-unit = HⁿSⁿ-gen

  read-degree : (n : ℕ) (u : coHom (suc n) (S₊ (suc n))) →
    Iso.fun (fst (degree n)) u ≡ Iso.fun (fst (Hⁿ-Sⁿ≅ℤ n)) u
  read-degree n u = refl
