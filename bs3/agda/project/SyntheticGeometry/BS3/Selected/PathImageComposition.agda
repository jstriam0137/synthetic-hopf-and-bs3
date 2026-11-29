{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PathImageComposition where

-- Ordinary path algebra for reading a complete image composition after
-- its two exact beta bindings. The concrete clients supply every path
-- explicitly; no large geometric conversion is left to implicit search.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

private variable ℓX ℓY : Level

mapped-append : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y : X} {z w v : Y}
  (p p′ : x ≡ y) (q q′ : f y ≡ z) (n : f x ≡ w) (d : w ≡ z) (t : z ≡ v)
  → p ≡ p′ → q ≡ q′ → cong f p ∙ q ≡ n ∙ d
  → cong f p′ ∙ (q′ ∙ t) ≡ n ∙ d ∙ t
mapped-append f p p′ q q′ n d t a b h = assoc (cong f p′) q′ t
  ∙ cong (_∙ t) (sym (cong₂ _∙_ (cong (cong f) a) b) ∙ h)
  ∙ sym (assoc n d t)

mapped-cancel : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y : X} {z w v : Y}
  (p p′ : x ≡ y) (q q′ : f y ≡ z) (n : f x ≡ w) (d : w ≡ z) (t : f y ≡ v)
  → p ≡ p′ → q ≡ q′ → cong f p ∙ q ≡ n ∙ d
  → cong f p′ ∙ t ≡ n ∙ d ∙ sym q′ ∙ t
mapped-cancel f p p′ q q′ n d t a b h =
  cong (cong f p′ ∙_) (sym (compPathl-cancel q′ t))
  ∙ mapped-append f p p′ q q′ n d (sym q′ ∙ t) a b h
