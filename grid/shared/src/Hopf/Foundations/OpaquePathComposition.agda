{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.OpaquePathComposition where

-- Seal elementary path operations before large cochain types are
-- substituted.  Every type and endpoint is an explicit argument, so
-- applying the operations does not infer endpoints by opening records.

open import Cubical.Foundations.Prelude

abstract
  concatenate : ∀ {ℓ} (A : Type ℓ) (x y z : A) →
    x ≡ y → y ≡ z → x ≡ z
  concatenate A x y z p q = p ∙ q

  mapPath : ∀ {ℓA ℓB} (A : Type ℓA) (B : Type ℓB)
    (f : A → B) (x y : A) → x ≡ y → f x ≡ f y
  mapPath A B f x y p = cong f p

  mapThen : ∀ {ℓA ℓB} (A : Type ℓA) (B : Type ℓB)
    (f : A → B) (x y : A) (z : B) →
    x ≡ y → f y ≡ z → f x ≡ z
  mapThen A B f x y z p q = cong f p ∙ q

  mapThenEquation : ∀ {ℓA ℓB} (A : Type ℓA) (B : Type ℓB)
    (f : A → B) (x y : A) (z : B) (p : x ≡ y) (q : f y ≡ z) →
    mapThen A B f x y z p q ≡ cong f p ∙ q
  mapThenEquation A B f x y z p q = refl

  thenMap : ∀ {ℓA ℓB} (A : Type ℓA) (B : Type ℓB)
    (f : A → B) (x : B) (y z : A) →
    x ≡ f y → y ≡ z → x ≡ f z
  thenMap A B f x y z p q = p ∙ cong f q

  concatenateThree : ∀ {ℓ} (A : Type ℓ) (w x y z : A) →
    w ≡ x → x ≡ y → y ≡ z → w ≡ z
  concatenateThree A w x y z p q r = p ∙ q ∙ r
