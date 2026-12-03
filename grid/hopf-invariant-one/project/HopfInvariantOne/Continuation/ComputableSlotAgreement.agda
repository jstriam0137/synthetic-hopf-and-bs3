{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.ComputableSlotAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero; isSetℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.ComputableCartesianSlot as C
import HopfInvariantOne.Continuation.ComputableSlotIndices as Index

private
  module Agree {ℓ : Level} (T : ℕ → ℕ → ℕ → Type ℓ) {i i′ j k k′ : ℕ}
    (a : i ≡ i′) (b : j ≡ j) (c : k ≡ k′) (x : T i j k) where
    P : ℕ → ℕ → Type ℓ
    P u v = T u v k
    E : ℕ → Type ℓ
    E u = P u j
    D = T i′ j
    abstract
      path : Index.cast D k k′ c (Index.cast E i i′ a x) ≡ subst D c (subst2 P a b x)
      path = Index.computes D c (Index.cast E i i′ a x) ∙ cong (subst D c)
        (Index.computes E a x ∙ cong (λ (h : j ≡ j) → subst2 P a h x) (isSetℕ j j refl b))

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  private
    module S = Slot.At F G f g
    module N = C.At F G f g
    T : ℕ → ℕ → ℕ → Type₀
    T i j k = S.CF i ⋀∙ S.CG j →∙ S.layer k 0 0
  abstract
    agrees : (p : ℕ) → N.one p ≡ S.one p
    agrees p = Agree.path T {i = Slot.advance p 0} {i′ = p} {j = 1} {k = p + 1} {k′ = suc p}
      (Slot.advance-add p 0) (+-zero 1) (+-suc p 0 ∙ cong suc (+-zero p)) (S.raw p 1 0 0)
