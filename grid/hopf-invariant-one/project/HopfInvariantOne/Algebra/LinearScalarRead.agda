{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.LinearScalarRead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.ScalarBasisRead as R
import HopfInvariantOne.Algebra.DirectSumSelection as DS

module At (I : Type₀) where
  module S = DS.Construction I (λ _ → Scalars)
  read = R.Construction.read I
  private
    add : ∀ (f g : I → Bool) x → read (λ i → f i ⊕ g i) .fst x ≡ read f .fst x ⊕ read g .fst x
    add f g = S.hom-agreement Scalars h z basis
      where
      h = read (λ i → f i ⊕ g i)
      z = addGroupHom S.Total Scalars (read f) (read g)
      basis : ∀ i b → h .fst (S.basis i .fst b) ≡ z .fst (S.basis i .fst b)
      basis i true = R.Construction.on-basis I (λ j → f j ⊕ g j) i ∙ sym (cong₂ _⊕_ (R.Construction.on-basis I f i) (R.Construction.on-basis I g i))
      basis i false = IsGroupHom.pres1 (compGroupHom (S.basis i) h .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (S.basis i) z .snd))
  transpose : ∀ {G : AbGroup ℓ-zero} (test : I → AbGroupHom G Scalars) → S.Total .fst → AbGroupHom G Scalars
  transpose test z .fst c = read (λ i → test i .fst c) .fst z
  transpose test z .snd = makeIsGroupHom λ c c′ → cong (λ f → read f .fst z) (funExt λ i → IsGroupHom.pres· (test i .snd) c c′)
    ∙ add (λ i → test i .fst c) (λ i → test i .fst c′) z
