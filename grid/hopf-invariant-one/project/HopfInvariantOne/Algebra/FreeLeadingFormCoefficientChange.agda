{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FreeLeadingFormCoefficientChange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupHom≡; GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as F

module At (P Q : AbGroup ℓ-zero) where
  private module Forms (K : AbGroup ℓ-zero) = F.At P Q K using (Forms; form-equal; vanishes)
  module Post {K L : AbGroup ℓ-zero} (e : AbGroupHom K L) where
    post : AbGroupHom (Forms.Forms K) (Forms.Forms L)
    post .fst f .fst = compGroupHom (f .fst) e
    post .fst f .snd = GroupHom≡ (funExt λ y → cong (e .fst) (Forms.vanishes K f y) ∙ IsGroupHom.pres1 (e .snd))
    post .snd = makeIsGroupHom λ f g → Forms.form-equal L (GroupHom≡ (funExt (λ x → IsGroupHom.pres· (e .snd) (f .fst .fst x) (g .fst .fst x))))
  numeric : AbGroupEquiv (Forms.Forms ℤ/2) (Forms.Forms Scalars)
  numeric .fst = isoToEquiv (iso (Post.post (GroupEquiv→GroupHom binary) .fst) (Post.post (GroupEquiv→GroupHom (invGroupEquiv binary)) .fst)
    (λ f → Forms.form-equal Scalars (GroupHom≡ (funExt (λ x → secEq (binary .fst) (f .fst .fst x)))))
    (λ f → Forms.form-equal ℤ/2 (GroupHom≡ (funExt (λ x → retEq (binary .fst) (f .fst .fst x))))))
  numeric .snd = Post.post (GroupEquiv→GroupHom binary) .snd
