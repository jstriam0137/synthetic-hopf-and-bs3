{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.TensorBasisAgreement where

-- Two homomorphisms out of a tensor of F₂-based groups agree on the
-- entire tensor as soon as they agree on pairs of specified basis vectors.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import HopfInvariantOne.Algebra.DirectSumSelection as Sum
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.TensorF2BasisComputation as Compute
import HopfInvariantOne.Algebra.TensorF2Bases as Tensor

module At (I J : Type₀) (A B : AbGroup ℓ-zero) where
  private
    module L = Sum.Construction I (λ _ → AC.Scalars) using (Total; basis)
    module R = Sum.Construction J (λ _ → AC.Scalars) using (Total; basis)
    module T = Sum.Construction (I × J) (λ _ → AC.Scalars) using (Total; basis; hom-agreement)

  module Bases (e : AbGroupEquiv L.Total A) (f : AbGroupEquiv R.Total B) where
    private
      E = Tensor.Construction.equivalence I J A B (invGroupEquiv e) (invGroupEquiv f)
      module C = Compute.Construction I J A B (invGroupEquiv e) (invGroupEquiv f) using (on-pure)
    pair : I → J → (A ⨂ B) .fst
    pair i j = e .fst .fst (L.basis i .fst true) ⊗ f .fst .fst (R.basis j .fst true)
    private
      on-pair : ∀ i j → E .fst .fst (pair i j) ≡ T.basis (i , j) .fst true
      on-pair i j = C.on-pure _ _ i j (retEq (e .fst) _) (retEq (f .fst) _)
      undo : ∀ i j → invEq (E .fst) (T.basis (i , j) .fst true) ≡ pair i j
      undo i j = cong (invEq (E .fst)) (sym (on-pair i j)) ∙ retEq (E .fst) (pair i j)

    agree : (Z : AbGroup ℓ-zero) (a b : AbGroupHom (A ⨂ B) Z)
      → (∀ i j → a .fst (pair i j) ≡ b .fst (pair i j)) → ∀ x → a .fst x ≡ b .fst x
    agree Z a b h x = cong (a .fst) (sym (retEq (E .fst) x))
      ∙ T.hom-agreement Z l r coeff (E .fst .fst x) ∙ cong (b .fst) (retEq (E .fst) x)
      where
      l = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv E)) a
      r = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv E)) b
      coeff : ∀ ij s → l .fst (T.basis ij .fst s) ≡ r .fst (T.basis ij .fst s)
      coeff (i , j) true = cong (a .fst) (undo i j) ∙ h i j ∙ cong (b .fst) (sym (undo i j))
      coeff ij false = cong (l .fst) (DS.base-neutral ij) ∙ IsGroupHom.pres1 (l .snd)
        ∙ sym (IsGroupHom.pres1 (r .snd)) ∙ cong (r .fst) (sym (DS.base-neutral ij))
