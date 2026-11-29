{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReaderTraceChain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

-- Expand a path expression in a dependent reader before changing its
-- coordinates. Each link carries its checked image under the observation.
module Observation {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} (f : A → B) where
  record Link (x y : A) : Type (ℓ-max ℓ ℓ') where
    constructor link
    field
      before : x ≡ y
      after : f x ≡ f y
      beta : cong f before ≡ after
  open Link

  keep : {x y : A} (p : x ≡ y) → Link x y
  keep p = link p (cong f p) refl

  data Chain (x : A) : A → Type (ℓ-max ℓ ℓ') where
    last : {y : A} → Link x y → Chain x y
    next : {y z : A} → Link x y → Chain y z → Chain x z

  source : {x y : A} → Chain x y → x ≡ y
  source (last p) = before p
  source (next p l) = before p ∙ source l

  image : {x y : A} → Chain x y → f x ≡ f y
  image (last p) = after p
  image (next p l) = after p ∙ image l

  compare : {x y : A} (l : Chain x y) → cong f (source l) ≡ image l
  compare (last p) = beta p
  compare (next p l) = congFunct f (before p) (source l) ∙ cong₂ _∙_ (beta p) (compare l)

  -- Pick the observed expression one link at a time, while preserving
  -- the original source path of the complete reader exactly.
  retarget : {x y : A} (p : Link x y) {q : f x ≡ f y} → after p ≡ q → Link x y
  retarget p {q} h = link (before p) q (beta p ∙ h)

  pack : {x y : A} (c : Chain x y) → Link x y
  pack c = link (source c) (image c) (compare c)

Parallel : ∀ {ℓ} {A : Type ℓ} {x y : A} → x ≡ y → Type ℓ
Parallel {x = x} {y = y} _ = x ≡ y
