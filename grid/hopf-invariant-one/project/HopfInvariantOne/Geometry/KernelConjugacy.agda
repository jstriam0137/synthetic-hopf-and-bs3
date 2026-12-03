{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.KernelConjugacy where

-- Kernels respect squares with specified group equivalences on both axes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInKer; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)

module Square {ℓ : Level} {A B C D : Group ℓ}
  (f : GroupHom A B) (g : GroupHom C D) (a : GroupEquiv A C) (b : GroupEquiv B D)
  (commutes : (x : A .fst) → b .fst .fst (f .fst x) ≡ g .fst (a .fst .fst x)) where
  private
    forward : (x : A .fst) → isInKer f x → isInKer g (a .fst .fst x)
    forward x z = sym (commutes x) ∙ cong (b .fst .fst) z ∙ IsGroupHom.pres1 (b .snd)
    backward : (x : A .fst) → isInKer g (a .fst .fst x) → isInKer f x
    backward x z = isoFunInjective (equivToIso (b .fst)) _ _
      (commutes x ∙ z ∙ sym (IsGroupHom.pres1 (b .snd)))

  equivalence : GroupEquiv (kerGroup f) (kerGroup g)
  equivalence .fst = Σ-cong-equiv-prop (a .fst) (isPropIsInKer f) (isPropIsInKer g) forward backward
  equivalence .snd = makeIsGroupHom λ x y → Σ≡Prop (isPropIsInKer g)
    (IsGroupHom.pres· (a .snd) (x .fst) (y .fst))

  projection : (x : kerGroup f .fst) → equivalence .fst .fst x .fst ≡ a .fst .fst (x .fst)
  projection x = refl
