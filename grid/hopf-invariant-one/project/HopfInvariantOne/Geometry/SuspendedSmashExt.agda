{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SuspendedSmashExt where

-- A homotopy on all pair vertices detects equality after suspension.
-- Adjunction makes the relevant target an actual loop space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso; fromSusp→toΩ)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose)
open import HopfInvariantOne.Geometry.SmashHomogeneousExt using (pair-ext)

suspended-pair-ext : ∀ {ℓ} {A B Z : Pointed ℓ} (f g : A ⋀∙ B →∙ Z)
  → ((a : typ A) (b : typ B) → f .fst (inr (a , b)) ≡ g .fst (inr (a , b)))
  → suspFun∙ (f .fst) ≡ suspFun∙ (g .fst)
suspended-pair-ext {A = A} {B} {Z} f g vertices =
  step f ∙ cong (Iso.fun ΩSuspAdjointIso) (pair-ext (isHomogeneousPath _ _)
      (η ∘∙ f) (η ∘∙ g) (λ a b → cong (η .fst) (vertices a b))) ∙ sym (step g)
  where
  ΣZ = Susp∙ (typ Z)
  η = fromSusp→toΩ {A = Z} (idfun∙ ΣZ)
  step : (v : A ⋀∙ B →∙ Z) → suspFun∙ (v .fst) ≡ Iso.fun ΩSuspAdjointIso (η ∘∙ v)
  step v = sym (∘∙-idʳ (suspFun∙ (v .fst)))
    ∙ cong (_∘∙ suspFun∙ (v .fst)) (sym (Iso.sec ΩSuspAdjointIso (idfun∙ ΣZ)))
    ∙ adjoint-precompose η v
