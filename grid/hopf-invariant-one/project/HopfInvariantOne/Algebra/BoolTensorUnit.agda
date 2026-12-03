{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.BoolTensorUnit where

-- BoolCR's additive group is the actual tensor unit for every
-- exponent-two abelian group. This is the BoolCR version needed by
-- the finite exterior coefficient and free bar presentations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Coeff
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor

module Construction {ℓ} (H : AbGroup ℓ)
  (double-zero : (x : H .fst) → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd)) where
  private module S = Coeff.Scalar H

  forward : AbGroupHom (H ⨂ AC.Scalars) H
  forward = ⨂→AbGroup-elim-hom H (λ xb → S.scale (xb .snd) (xb .fst))
    (λ x a b → S.coefficient-linear double-zero a b x)
    (λ x y b → S.linear b x y) refl

  backward : AbGroupHom H (H ⨂ AC.Scalars)
  backward = lIncl⨂ {G = H} {H = AC.Scalars} true

  forward-backward : (x : H .fst) → forward .fst (backward .fst x) ≡ x
  forward-backward x = refl

  private
    pure : (x : H .fst) (b : Bool) → backward .fst (forward .fst (x ⊗ b)) ≡ x ⊗ b
    pure x false = ⊗AnnihilL {AGr = H} {BGr = AC.Scalars} true
      ∙ sym (⊗AnnihilR {AGr = H} {BGr = AC.Scalars} x)
    pure x true = refl

  backward-forward : (x : (H ⨂ AC.Scalars) .fst) → backward .fst (forward .fst x) ≡ x
  backward-forward = Tensor.hom-ext {A = H} {B = AC.Scalars} {C = H ⨂ AC.Scalars}
    (compGroupHom forward backward) idGroupHom pure

  equivalence : AbGroupEquiv (H ⨂ AC.Scalars) H
  equivalence .fst = isoToEquiv (iso (forward .fst) (backward .fst) forward-backward backward-forward)
  equivalence .snd = forward .snd
