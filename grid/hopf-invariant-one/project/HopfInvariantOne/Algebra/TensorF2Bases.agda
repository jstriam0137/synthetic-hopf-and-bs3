{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TensorF2Bases where

-- Actual F₂ direct-sum bases tensor to the ordered product basis.
-- The coefficient tensor BoolCR⊗BoolCR is identified by its genuine
-- tensor-unit equivalence, not by a dimension calculation.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.BoolTensorUnit as Unit
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.DirectSumEquivalences as Sum
import HopfInvariantOne.Algebra.TensorDirectSum as Distribute
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor

module Construction (I J : Type₀) (A B : AbGroup ℓ-zero)
  (e : AbGroupEquiv A (Selection.Construction.Total I (λ _ → AC.Scalars)))
  (f : AbGroupEquiv B (Selection.Construction.Total J (λ _ → AC.Scalars))) where
  private
    scalar-unit = Unit.Construction.equivalence AC.Scalars
      (CF.CharacteristicTwo.double-zero BoolCR refl)

  Target : AbGroup ℓ-zero
  Target = Selection.Construction.Total (I × J) (λ _ → AC.Scalars)

  equivalence : AbGroupEquiv (A ⨂ B) Target
  equivalence = compGroupEquiv (Tensor.Equivalence.equivalence e f)
    (compGroupEquiv (Distribute.Construction.equivalence I J (λ _ → AC.Scalars) (λ _ → AC.Scalars))
      (Sum.Components.equivalence (I × J) (λ _ → AC.Scalars ⨂ AC.Scalars) (λ _ → AC.Scalars)
        (λ _ → scalar-unit)))
