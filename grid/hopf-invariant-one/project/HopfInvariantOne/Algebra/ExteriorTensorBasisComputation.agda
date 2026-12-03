{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorTensorBasisComputation where

-- Literal basis formulas for the finite tensor presentation. These
-- formulas retain the ordered degree vector and coefficient pair.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.ExteriorOneResolution as One
import HopfInvariantOne.Algebra.ExteriorTensorBasis as B
import HopfInvariantOne.Algebra.DirectSumEquivalences as Sum
import HopfInvariantOne.Algebra.TensorDirectSum as Distribute

module At (n : ℕ) where
  private
    module D = Distribute.Construction ℕ (B.Index n)
      (λ _ → One.Coefficients.A) (λ _ → B.Coefficient n)
    module S = Sum.Components (B.Index (suc n))
      (λ _ → One.Coefficients.A ⨂ B.Coefficient n) (λ _ → B.Coefficient (suc n))
      (λ _ → B.Coefficients.equivalence n)

  encode-tensor-basis : (k : ℕ) (i : B.Index n)
    (a : One.Coefficients.A .fst) (r : B.Coefficient n .fst)
    → B.encode (suc n) .fst
        (One.Total.basis k .fst a ⊗ B.decode n .fst (B.Basis.basis n i .fst r))
      ≡ B.Basis.basis (suc n) (k , i) .fst
        (B.Coefficients.equivalence n .fst .fst (a ⊗ r))
  encode-tensor-basis k i a r = cong
    (λ z → S.forward .fst (D.forward .fst (One.Total.basis k .fst a ⊗ z)))
    (B.encode-decode n (B.Basis.basis n i .fst r))

  decode-basis : (k : ℕ) (i : B.Index n) (r s : B.Coefficient n .fst)
    → B.decode (suc n) .fst (B.Basis.basis (suc n) (k , i) .fst (r , s))
      ≡ (One.Total.basis k .fst (true , false) ⊗ B.decode n .fst (B.Basis.basis n i .fst r))
        +⊗ (One.Total.basis k .fst (false , true) ⊗ B.decode n .fst (B.Basis.basis n i .fst s))
  decode-basis k i r s = refl
