{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareImageRouteCancellation where

-- Solve the two complete image composition equations after retaining a
-- chosen correction of their common final reading gauge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

private variable ℓ : Level

source : {A : Type ℓ} {x y z z′ w : A}
  (a : x ≡ y) (p : y ≡ w) (n : x ≡ z) (d : z ≡ w)
  (q : z ≡ z′) → a ∙ p ≡ n ∙ d
  → p ≡ sym a ∙ (n ∙ q) ∙ (sym q ∙ d)
source a p n d q h = sym (compPathl-cancel (sym a) p)
  ∙ cong (sym a ∙_) h
  ∙ cong (λ r → sym a ∙ n ∙ r) (sym (compPathl-cancel q d))
  ∙ cong (sym a ∙_) (assoc n q (sym q ∙ d))

target : {A : Type ℓ} {x z z′ w : A}
  (p : x ≡ w) (n : x ≡ z) (d : z ≡ w) (q : z ≡ z′)
  → p ≡ n ∙ d → sym (n ∙ q) ∙ p ≡ sym q ∙ d
target p n d q h = cong (_∙ p) (symDistr n q)
  ∙ sym (assoc (sym q) (sym n) p)
  ∙ cong (sym q ∙_)
    (cong (sym n ∙_) h ∙ compPathl-cancel (sym n) d)
