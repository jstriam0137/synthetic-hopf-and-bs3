{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.CapRouteCancellation where

-- Ordinary path algebra for removing the square projections of the
-- intermediate complete cap actions.  Every supplied path is retained;
-- no uniqueness of a fixed square or its path space is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

private variable ℓ : Level

source : {A : Type ℓ} {x a b c d e z : A}
  (r : x ≡ a) (p : b ≡ a) (q : c ≡ b)
  (v : d ≡ c) (w : d ≡ e) (h : e ≡ z) (s : b ≡ z)
  → w ∙ h ≡ v ∙ q ∙ s
  → (r ∙ (sym p ∙ sym q) ∙ sym v ∙ w) ∙ h ≡ r ∙ sym p ∙ s
source r p q v w h s comparison =
  sym (assoc r ((sym p ∙ sym q) ∙ sym v ∙ w) h)
  ∙ cong (r ∙_) (sym (assoc (sym p ∙ sym q) (sym v ∙ w) h))
  ∙ cong (λ a → r ∙ (sym p ∙ sym q) ∙ a) (sym (assoc (sym v) w h))
  ∙ cong (r ∙_) (sym (assoc (sym p) (sym q) (sym v ∙ w ∙ h)))
  ∙ cong (λ a → r ∙ sym p ∙ a)
    (cong (λ a → sym q ∙ sym v ∙ a) comparison
      ∙ cong (sym q ∙_) (compPathl-cancel (sym v) (q ∙ s))
      ∙ compPathl-cancel (sym q) s)

target : {A : Type ℓ} {x a b c d e z : A}
  (w : x ≡ a) (h : a ≡ b) (v : x ≡ c) (q : c ≡ d) (s : d ≡ b)
  (p : d ≡ e) (r : e ≡ z)
  → w ∙ h ≡ v ∙ q ∙ s
  → sym w ∙ v ∙ (q ∙ p) ∙ r ≡ h ∙ sym s ∙ p ∙ r
target w h v q s p r comparison =
  cong (λ a → sym w ∙ v ∙ a) (sym (assoc q p r))
  ∙ assoc (sym w) v (q ∙ p ∙ r)
  ∙ assoc (sym w ∙ v) q (p ∙ r)
  ∙ cong (_∙ (p ∙ r)) solve
  ∙ sym (assoc h (sym s) (p ∙ r))
  where
  prefix = (sym w ∙ v) ∙ q
  close : prefix ∙ s ≡ h
  close = sym (assoc (sym w ∙ v) q s)
    ∙ sym (assoc (sym w) v (q ∙ s))
    ∙ cong (sym w ∙_) (sym comparison)
    ∙ compPathl-cancel (sym w) h
  solve : prefix ≡ h ∙ sym s
  solve = sym (compPathr-cancel (sym s) prefix)
    ∙ cong (_∙ sym s) close

join : {A : Type ℓ} {x a b c d e : A}
  (p : x ≡ a) (q : a ≡ b) (r : x ≡ c) (s : c ≡ b) (t : b ≡ d) (u : d ≡ e)
  → p ∙ q ≡ r ∙ s
  → p ∙ (q ∙ t ∙ u) ≡ r ∙ s ∙ t ∙ u
join p q r s t u comparison = assoc p q (t ∙ u)
  ∙ cong (_∙ (t ∙ u)) comparison
  ∙ sym (assoc r s (t ∙ u))
