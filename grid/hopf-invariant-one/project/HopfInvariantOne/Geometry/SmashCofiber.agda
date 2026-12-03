{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.SmashCofiber where

-- Smashing preserves actual pointed cofiber mapping data. Every path
-- below is a path of pointed maps, including its basepoint square.
-- This is an untruncated mapping-type equivalence, before any cohomology.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone

private variable ℓ : Level

coneSmashIso : {A A' : Pointed ℓ} (f : A →∙ A') (B Z : Pointed ℓ)
  → Iso (Cone.PointedCone f (B →∙ Z ∙)) (Cone.PointedCone (f ⋀→∙ idfun∙ B) Z)
coneSmashIso {A = A} {A' = A'} f B Z = Σ-cong-iso (Smash.adjunctionIso A' B Z)
  (λ q → compIso (congIso (Smash.adjunctionIso A B Z))
    (compIso (equivToIso (compPathlEquiv (Smash.uncurry-precompose f q)))
      (equivToIso (compPathrEquiv (Smash.uncurry-constant A B Z)))))

coneSmash-map : {A A' : Pointed ℓ} (f : A →∙ A') (B Z : Pointed ℓ)
  (q : A' →∙ (B →∙ Z ∙)) (h : q ∘∙ f ≡ const∙ A (B →∙ Z ∙))
  → Iso.fun (coneSmashIso f B Z) (q , h) .fst ≡ Smash.uncurry q
coneSmash-map f B Z q h = refl

coneSmash-nullhomotopy : {A A' : Pointed ℓ} (f : A →∙ A') (B Z : Pointed ℓ)
  (q : A' →∙ (B →∙ Z ∙)) (h : q ∘∙ f ≡ const∙ A (B →∙ Z ∙))
  → Iso.fun (coneSmashIso f B Z) (q , h) .snd
    ≡ (Smash.uncurry-precompose f q ∙ cong Smash.uncurry h) ∙ Smash.uncurry-constant A B Z
coneSmash-nullhomotopy f B Z q h = refl

cofiberSmashMappingIso : {A A' : Pointed ℓ} (f : A →∙ A') (B Z : Pointed ℓ)
  → Iso (cofib∙ (f .fst) ⋀∙ B →∙ Z) (cofib∙ ((f ⋀→∙ idfun∙ B) .fst) →∙ Z)
cofiberSmashMappingIso f B Z = compIso (invIso (Smash.adjunctionIso (cofib∙ (f .fst)) B Z))
  (compIso (invIso (Cone.pointedConeMappingIso f (B →∙ Z ∙)))
    (compIso (coneSmashIso f B Z) (Cone.pointedConeMappingIso (f ⋀→∙ idfun∙ B) Z)))

module Comparison {A A' : Pointed ℓ} (f : A →∙ A') (B : Pointed ℓ) where
  Source = cofib∙ ((f ⋀→∙ idfun∙ B) .fst)
  Target = cofib∙ (f .fst) ⋀∙ B

  forward : Source →∙ Target
  forward = Iso.fun (cofiberSmashMappingIso f B Target) (idfun∙ Target)

  backward : Target →∙ Source
  backward = Iso.inv (cofiberSmashMappingIso f B Source) (idfun∙ Source)

  -- The two canonical comparison maps are defined here. Inverse laws
  -- require the naturality calculation for this mapping equivalence;
  -- those laws are not silently inferred from a family of isomorphisms.
