{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.InverseConeFace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)

reflected : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} (e : X ≃ Y)
  {a b : X} (q : a ≡ b) (p : e .fst a ≡ e .fst b) → cong (e .fst) q ≡ p
  → PathP (λ t → retEq e a t ≡ retEq e b t) (cong (invEq e) p) q
reflected e {a} {b} q p eq =
  subst (λ l → PathP (λ t → retEq e a t ≡ retEq e b t) (cong (invEq e) l) q)
    eq (λ t s → retEq e (q s) t)

module Cone {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} (f : X → Y) where
  c : (x : X) → Path (cofib f) (inl tt) (inr (f x))
  c = push
  ambient : Y → cofib f
  ambient = inr
  slide : {a b : X} (p : a ≡ b) → c a ∙ cong (λ x → ambient (f x)) p ≡ c b
  slide {a} = J (λ b p → c a ∙ cong (λ x → ambient (f x)) p ≡ c b) (sym (rUnit (c a)))
