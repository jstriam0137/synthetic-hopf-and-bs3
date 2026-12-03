{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.TransportConeFace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

pull : ∀ {ℓ ℓ' ℓ''} {X : Type ℓ} {Y : Type ℓ'} {Z : Type ℓ''}
  (q : X → Y) (h : Y → Z) {a b : X} (p : a ≡ b) (r : q a ≡ q b)
  (e : cong q p ≡ r) {c d : Z} (u : h (q a) ≡ c) (v : h (q b) ≡ d)
  (t : c ≡ d) → PathP (λ i → u i ≡ v i) (cong h r) t
  → PathP (λ i → u i ≡ v i) (cong (h ∘ q) p) t
pull q h p r e u v t s = subst (λ l → PathP (λ i → u i ≡ v i) (cong h l) t) (sym e) s
