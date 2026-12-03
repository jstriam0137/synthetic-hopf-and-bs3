{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.WedgeHeadInverse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
open import Cubical.HITs.Pushout.Base using (inl)
import HopfInvariantOne.Geometry.WedgeEquivalence as WE

module At {ℓ : Level} (A B C T : Pointed ℓ) (split : T ≃∙ (A ⋁∙ₗ B)) (tail : B ≃∙ C)
  (entry : typ A → typ T) (reads : (z : typ A) → split .fst .fst (entry z) ≡ inl z) where
  private
    w = WE.right A tail
    full = compEquiv∙ split w
    back = ≃∙map (invEquiv∙ full) .fst
    inc : typ A → typ (A ⋁∙ₗ B)
    inc = inl
    forward : (z : typ A) → full .fst .fst (entry z) ≡ inl z
    forward z = cong {x = split .fst .fst (entry z)} {y = inc z} (w .fst .fst) (reads z)
  abstract
    section : (z : typ A) → back (inl z) ≡ entry z
    section z = cong {x = inl z} {y = full .fst .fst (entry z)} back (sym (forward z))
      ∙ (λ i → ≃∙→ret/sec∙ full .fst i .fst (entry z))
