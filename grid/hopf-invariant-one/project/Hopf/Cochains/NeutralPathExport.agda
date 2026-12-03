{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.NeutralPathExport where

-- Reuse a path operation on neutral types through a module application.
-- These are ordinary paths; no proof is erased or treated as irrelevant.
open import Cubical.Foundations.Prelude

module Congruence {ℓA ℓB : Level} {A : Type ℓA} {B : Type ℓB}
  (f : A → B) (a b : A) (path : a ≡ b) where
  comparison : f a ≡ f b
  comparison = cong f path

module Through {ℓA ℓB : Level} {A : Type ℓA} {B : Type ℓB}
  (f : A → B) (a b : A) (start : B)
  (first : start ≡ f a) (next : a ≡ b) where
  comparison : start ≡ f b
  comparison = first ∙ cong f next
