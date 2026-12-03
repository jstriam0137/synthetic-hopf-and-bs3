{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCongruence where

-- The actual smash of two pointed equivalences is a pointed equivalence.
-- Both inverse laws follow from the pinned smash composition law.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp; ⋀→∙-idfun)

module Construction {ℓ : Level} {A A' B B' : Pointed ℓ}
  (e : A ≃∙ A') (f : B ≃∙ B') where

  forward : A ⋀∙ B →∙ A' ⋀∙ B'
  forward = ≃∙map e ⋀→∙ ≃∙map f

  backward : A' ⋀∙ B' →∙ A ⋀∙ B
  backward = ≃∙map (invEquiv∙ e) ⋀→∙ ≃∙map (invEquiv∙ f)

  backward-forward : backward ∘∙ forward ≡ idfun∙ (A ⋀∙ B)
  backward-forward =
    sym (⋀→∙-comp (≃∙map e) (≃∙map (invEquiv∙ e))
      (≃∙map f) (≃∙map (invEquiv∙ f)))
    ∙ cong₂ _⋀→∙_ (≃∙→ret/sec∙ e .fst) (≃∙→ret/sec∙ f .fst)
    ∙ ⋀→∙-idfun

  forward-backward : forward ∘∙ backward ≡ idfun∙ (A' ⋀∙ B')
  forward-backward =
    sym (⋀→∙-comp (≃∙map (invEquiv∙ e)) (≃∙map e)
      (≃∙map (invEquiv∙ f)) (≃∙map f))
    ∙ cong₂ _⋀→∙_ (≃∙→ret/sec∙ e .snd) (≃∙→ret/sec∙ f .snd)
    ∙ ⋀→∙-idfun

  equivalence : A ⋀∙ B ≃∙ A' ⋀∙ B'
  equivalence = isoToEquiv (iso (forward .fst) (backward .fst)
    (funExt⁻ (cong fst forward-backward)) (funExt⁻ (cong fst backward-forward))) , refl
