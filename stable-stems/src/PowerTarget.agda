{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerTarget where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn using (S₊)
open import PowerAgreement using (T; o; Hit; Null; dimension; module CompareSections)
open import PowerTargetHit using (Map; hit-all)
import PowerEven

private
  square : (Y : Type₀) → Map Y → Map Y
  square Y f y = f y ∙ f y

  Local : Type₀ → Type₀
  Local Y = (n : ℕ) → n ≤ 2 → (f : S₊ (suc (dimension n)) → Map Y) → Null (square Y ∘ f)

module On (D : T → Type₀) (d : (x : T) → D x) (ch : D o ≃ S₊ 11) where
  V : T → Type₀
  V = Map ∘ D
  Q : (x : T) → V x → V x
  Q x = square (D x)

  abstract
    hit : (v : V o) → Hit V 4 v
    hit = hit-all D d ch

    even : CompareSections.Even V Q
    even = subst Local (sym (ua ch)) PowerEven.even
