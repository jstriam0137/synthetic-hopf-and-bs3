{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BinaryBasisHomEquality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.DirectSumSelection as DS

module At (I : Type₀) (X Y : AbGroup ℓ-zero) where
  module S = DS.Construction I (λ _ → Scalars) using (Total; basis; hom-agreement)
  agree : (e : AbGroupEquiv S.Total X) (c : I → X .fst)
    (generates : ∀ v → e .fst .fst (S.basis v .fst true) ≡ c v)
    (l r : AbGroupHom X Y) (at : ∀ v → l .fst (c v) ≡ r .fst (c v)) → ∀ x → l .fst x ≡ r .fst x
  agree e c generates l r at x = sym (cong (l .fst) (secEq (e .fst) x))
    ∙ S.hom-agreement Y left right on (invEq (e .fst) x) ∙ cong (r .fst) (secEq (e .fst) x)
    where
    left right : AbGroupHom S.Total Y
    left = compGroupHom (GroupEquiv→GroupHom e) l
    right = compGroupHom (GroupEquiv→GroupHom e) r
    on : ∀ v b → left .fst (S.basis v .fst b) ≡ right .fst (S.basis v .fst b)
    on v true = cong (l .fst) (generates v) ∙ at v ∙ cong (r .fst) (sym (generates v))
    on v false = IsGroupHom.pres1 (compGroupHom (S.basis v) left .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (S.basis v) right .snd))
