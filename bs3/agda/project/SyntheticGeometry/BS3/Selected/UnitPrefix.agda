{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.UnitPrefix where

-- The precise unit-discard square used by the signed profile.  Its
-- naturality removes an auxiliary prefix without changing any marked
-- square of the selected construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

private variable ℓ : Level

discard : {X : Type ℓ} {x y : X} (p : x ≡ y) → refl ∙ p ≡ p
discard p = Square→compPath (λ i j → p j) ∙ sym (rUnit p)

natural : {X : Type ℓ} {x y : X} {p q : x ≡ y} (a : p ≡ q)
  → cong (refl ∙_) a ∙ discard q ≡ discard p ∙ a
natural a = Square→compPath (λ i j → discard (a i) j)

cancel : {X : Type ℓ} {x y : X} {p q : x ≡ y} (a : p ≡ q)
  → sym (discard p ∙ refl) ∙ (cong (refl ∙_) a ∙ discard q) ≡ a
cancel {p = p} {q} a = cong (λ z → sym z ∙ (cong (refl ∙_) a ∙ discard q))
    (sym (rUnit (discard p)))
  ∙ cong (sym (discard p) ∙_) (natural a)
  ∙ compPathl-cancel (sym (discard p)) a

