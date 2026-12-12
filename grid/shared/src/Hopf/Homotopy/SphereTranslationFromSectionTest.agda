{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.SphereTranslationFromSectionTest where

-- The final test of a raw unit translation uses equality of WHOLE
-- sections in the actual chart. It is a consumer of that equality;
-- neither the carrier comparison nor its universality is assumed closed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn using (S₊)
open import Hopf.Homotopy.SphereProbes using (Probe; probeDetects)

module Construction {ℓ : Level} (n : ℕ) (Sections : Type ℓ)
  (chart : (S₊ n → Probe n) ≃ Sections)
  (translation : S₊ n → S₊ n)
  (observation : (S₊ n → Probe n) → Sections)
  (universal : isEquiv observation)
  (readback : (f : S₊ n → Probe n) →
    observation f ≡ equivFun chart (f ∘ translation)) where

  probeEquivalence : (S₊ n → Probe n) ≃ (S₊ n → Probe n)
  probeEquivalence = compEquiv (observation , universal) (invEquiv chart)

  probeReadback : (f : S₊ n → Probe n) →
    equivFun probeEquivalence f ≡ f ∘ translation
  probeReadback f = cong (invEq chart) (readback f) ∙ retEq chart (f ∘ translation)

  precompositionEquivalence : isEquiv (λ (f : S₊ n → Probe n) → f ∘ translation)
  precompositionEquivalence = subst isEquiv (funExt probeReadback) (snd probeEquivalence)

  translationEquivalence : isEquiv translation
  translationEquivalence = probeDetects n translation precompositionEquivalence
