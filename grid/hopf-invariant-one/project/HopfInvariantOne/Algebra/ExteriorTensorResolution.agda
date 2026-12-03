{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ExteriorTensorResolution where

-- Every finite tensor of the actual one-generator repeated-u
-- complexes has its actual scalar augmentation and an explicit
-- contraction. This is the underlying augmented complex required
-- by the exterior-algebra resolution argument. Comparison with the
-- May cobar complex and its grading remain separate constructions.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorOneResolution as One

one-augmented : AC.Augmented One.Total.Group
one-augmented .AC.Augmented.complex = One.Total.contracted
one-augmented .AC.Augmented.augmentation = One.Total.augmentation
one-augmented .AC.Augmented.unit = One.Total.unit
one-augmented .AC.Augmented.augmentation-unit = One.Total.augmentation-unit
one-augmented .AC.Augmented.projection-is-augmentation = One.Total.projection-is-augmentation

Group : ℕ → AbGroup ℓ-zero
Group zero = AC.Scalars
Group (suc n) = One.Total.Group ⨂ Group n

augmented : (n : ℕ) → AC.Augmented (Group n)
augmented zero = AC.scalar-augmented
augmented (suc n) = AC.Tensor.augmented One.Total.Group (Group n) one-augmented (augmented n)

complex : (n : ℕ) → TC.Contracted (Group n)
complex n = AC.Augmented.complex (augmented n)

differential homotopy : (n : ℕ) → AbGroupHom (Group n) (Group n)
differential n = TC.Contracted.differential (complex n)
homotopy n = TC.Contracted.homotopy (complex n)

augmentation : (n : ℕ) → AbGroupHom (Group n) AC.Scalars
augmentation n = AC.Augmented.augmentation (augmented n)

unit : (n : ℕ) → AbGroupHom AC.Scalars (Group n)
unit n = AC.Augmented.unit (augmented n)

differential-squared : (n : ℕ) (x : Group n .fst)
  → differential n .fst (differential n .fst x) ≡ AbGroupStr.0g (Group n .snd)
differential-squared n = TC.Contracted.differential-squared (complex n)

augmentation-unit : (n : ℕ) (b : Bool) → augmentation n .fst (unit n .fst b) ≡ b
augmentation-unit n = AC.Augmented.augmentation-unit (augmented n)

augmented-exact : (n : ℕ) (x : Group n .fst)
  → differential n .fst x ≡ AbGroupStr.0g (Group n .snd)
  → augmentation n .fst x ≡ false
  → differential n .fst (homotopy n .fst x) ≡ x
augmented-exact n = AC.Exactness.cycle-primitive (Group n) (augmented n)

tensor-differential : (n : ℕ) (x : One.Total.Group .fst) (y : Group n .fst)
  → differential (suc n) .fst (x ⊗ y)
    ≡ AbGroupStr._+_ (Group (suc n) .snd)
      (One.Total.differential .fst x ⊗ y) (x ⊗ differential n .fst y)
tensor-differential n x y = refl
