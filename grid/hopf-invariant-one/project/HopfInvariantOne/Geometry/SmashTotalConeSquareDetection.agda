{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashTotalConeSquareDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathrEquiv; compPath→Square)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Test

module At {ℓ : Level} (A C Z : Pointed ℓ) where
  M = A ⋀∙ C →∙ Z
  z = const∙ (A ⋀∙ C) Z
  ev : typ A → typ C → M → typ Z
  ev a c h = h .fst (inr (a , c))
  paths : {u v : M} (end : v ≡ z) (p q : u ≡ v)
    → ((a : typ A) (c : typ C) → cong (ev a c) p ≡ cong (ev a c) q) → p ≡ q
  paths end p q core = invEq (congEquiv (compPathrEquiv end))
    (Test.smash-null-square-from-core refl (p ∙ end) (q ∙ end) λ a c →
      cong-∙ (ev a c) p end ∙ cong (_∙ cong (ev a c) end) (core a c)
      ∙ sym (cong-∙ (ev a c) q end) ∙ lUnit _)
  square : {u v w t : M} (end : t ≡ z) (p : u ≡ v) (q : w ≡ t) (h : u ≡ w) (k : v ≡ t)
    → ((a : typ A) (c : typ C) → cong (ev a c) h ∙ cong (ev a c) q ≡ cong (ev a c) p ∙ cong (ev a c) k)
    → Square p q h k
  square end p q h k cores = compPath→Square (paths end (h ∙ q) (p ∙ k)
    (λ a c → cong-∙ (ev a c) h q ∙ cores a c ∙ sym (cong-∙ (ev a c) p k)))
