{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TensorF2BasisComputation where

-- Exact pure-tensor computation for the actual F₂ tensor basis.
-- The result refers to TensorF2Bases.equivalence itself.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.BoolTensorUnit as Unit
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.DirectSumEquivalences as Sum
import HopfInvariantOne.Algebra.TensorDirectSum as Distribute
import HopfInvariantOne.Algebra.TensorF2Bases as Basis

module Construction (I J : Type₀) (A B : AbGroup ℓ-zero)
  (e : AbGroupEquiv A (Selection.Construction.Total I (λ _ → AC.Scalars)))
  (f : AbGroupEquiv B (Selection.Construction.Total J (λ _ → AC.Scalars))) where
  private
    module L = Selection.Construction I (λ _ → AC.Scalars)
    module R = Selection.Construction J (λ _ → AC.Scalars)
    module T = Selection.Construction (I × J) (λ _ → AC.Scalars)
    module D = Distribute.Construction I J (λ _ → AC.Scalars) (λ _ → AC.Scalars)
    scalar-unit = Unit.Construction.equivalence AC.Scalars
      (CF.CharacteristicTwo.double-zero BoolCR refl)
    module S = Sum.Components (I × J)
      (λ _ → AC.Scalars ⨂ AC.Scalars) (λ _ → AC.Scalars) (λ _ → scalar-unit)
    module E = Basis.Construction I J A B e f

  on-pure : (a : A .fst) (b : B .fst) (i : I) (j : J)
    → e .fst .fst a ≡ L.basis i .fst true
    → f .fst .fst b ≡ R.basis j .fst true
    → E.equivalence .fst .fst (_⊗_ {AGr = A} {BGr = B} a b)
      ≡ T.basis (i , j) .fst true
  on-pure a b i j pa pb = cong (λ z → S.forward .fst (D.forward .fst z))
    (cong₂ (_⊗_ {AGr = L.Total} {BGr = R.Total}) pa pb)
