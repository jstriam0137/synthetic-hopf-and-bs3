{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.AngularPathAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

private
  variable ℓ : Level
           A : Type ℓ
           x y z : A

cross : (p : y ≡ z) (q : x ≡ z) → (q ∙ sym p) ∙ p ≡ q
cross p q = sym (assoc q (sym p) p)
  ∙ cong (q ∙_) (lCancel p) ∙ sym (rUnit q)

recenter : (h : x ≡ y) (n : y ≡ z) (s : x ≡ z) (c : h ∙ n ≡ s)
  → h ∙ (n ∙ sym n) ≡ s ∙ sym n
recenter h n s c = assoc h n (sym n) ∙ cong (_∙ sym n) c

canonical-cross : (p : y ≡ z) (q : x ≡ z)
  → (q ∙ sym p) ∙ (p ∙ sym p) ≡ q ∙ sym p
canonical-cross p q = cong ((q ∙ sym p) ∙_) (rCancel p)
  ∙ sym (rUnit (q ∙ sym p))

