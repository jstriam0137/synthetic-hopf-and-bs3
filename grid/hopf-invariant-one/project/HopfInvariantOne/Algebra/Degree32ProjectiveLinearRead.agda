{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.Degree32ProjectiveLinearRead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_; _and_)
open import Cubical.Data.Bool.Properties using (⊕-assoc; ⊕-comm; ⊕-identityʳ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable using (entry; recover; rows; sum; indicator; separates)

exchange : (a b c d : Bool) → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
exchange a b c d = sym (⊕-assoc a b (c ⊕ d)) ∙ cong (a ⊕_)
  (⊕-assoc b c d ∙ cong (_⊕ d) (⊕-comm b c) ∙ sym (⊕-assoc c b d)) ∙ ⊕-assoc a c (b ⊕ d)

private
  plus : (rs : List Index) (x y : Index → Bool) → sum rs (λ j → x j ⊕ y j) ≡ sum rs x ⊕ sum rs y
  plus [] x y = refl
  plus (r ∷ rs) x y = cong ((x r ⊕ y r) ⊕_) (plus rs x y) ∙ exchange (x r) (y r) (sum rs x) (sum rs y)
  sum-zero : (rs : List Index) → sum rs (λ _ → false) ≡ false
  sum-zero [] = refl
  sum-zero (r ∷ rs) = sum-zero rs

values : List Index → Index → Bool
values [] r = false
values (w ∷ ws) r = entry r w ⊕ values ws r
parity : Index → List Index → Bool
parity a [] = false
parity a (w ∷ ws) = indicator a w ⊕ parity a ws

recovers : (a : Index) (ws : List Index) → recover a (values ws) ≡ parity a ws
recovers a [] = sum-zero (rows a)
recovers a (w ∷ ws) = plus (rows a) (λ r → entry r w) (values ws)
  ∙ cong₂ _⊕_ (separates a w) (recovers a ws)
