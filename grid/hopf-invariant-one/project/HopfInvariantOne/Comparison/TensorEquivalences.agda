{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Comparison.TensorEquivalences where

-- Universe-polymorphic functoriality for the actual pinned tensor HIT.
-- Equality of homomorphisms is determined by their pure tensors.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private
  variable
    ℓA ℓB ℓC ℓD : Level

hom-ext : {A : AbGroup ℓA} {B : AbGroup ℓB} {C : AbGroup ℓC}
  (f g : AbGroupHom (A ⨂ B) C)
  → ((a : A .fst) (b : B .fst) → f .fst (a ⊗ b) ≡ g .fst (a ⊗ b))
  → (x : A ⨂₁ B) → f .fst x ≡ g .fst x
hom-ext {C = C} f g pure = ⊗elimProp (λ _ → AbGroupStr.is-set (C .snd) _ _)
  pure
  (λ x y px py → IsGroupHom.pres· (f .snd) x y
    ∙ cong₂ (AbGroupStr._+_ (C .snd)) px py
    ∙ sym (IsGroupHom.pres· (g .snd) x y))

module Equivalence {A : AbGroup ℓA} {B : AbGroup ℓB}
  {C : AbGroup ℓC} {D : AbGroup ℓD}
  (e : AbGroupEquiv A C) (f : AbGroupEquiv B D) where

  forward : AbGroupHom (A ⨂ B) (C ⨂ D)
  forward = inducedHom⨂ (GroupEquiv→GroupHom e) (GroupEquiv→GroupHom f)

  backward : AbGroupHom (C ⨂ D) (A ⨂ B)
  backward = inducedHom⨂ (GroupEquiv→GroupHom (invGroupEquiv e))
    (GroupEquiv→GroupHom (invGroupEquiv f))

  tensor-iso : Iso (A ⨂₁ B) (C ⨂₁ D)
  tensor-iso .Iso.fun = forward .fst
  tensor-iso .Iso.inv = backward .fst
  tensor-iso .Iso.sec = hom-ext (compGroupHom backward forward) idGroupHom
    (λ c d → cong₂ _⊗_ (secEq (e .fst) c) (secEq (f .fst) d))
  tensor-iso .Iso.ret = hom-ext (compGroupHom forward backward) idGroupHom
    (λ a b → cong₂ _⊗_ (retEq (e .fst) a) (retEq (f .fst) b))

  equivalence : AbGroupEquiv (A ⨂ B) (C ⨂ D)
  equivalence .fst = isoToEquiv tensor-iso
  equivalence .snd = forward .snd

