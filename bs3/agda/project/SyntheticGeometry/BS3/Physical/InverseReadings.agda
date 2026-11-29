{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.InverseReadings where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathr-cancel)

private
  variable ℓX ℓY : Level

remove-loop : {X Y Z : Type} (f : X → Y) (g : Z → X)
  {x : Z} {y : X} {z : Y} (p : g x ≡ y) (q : x ≡ x) (trivial : q ≡ refl) (r : f (g x) ≡ z)
  → cong f (sym p) ∙ (sym (cong f (cong g q)) ∙ r) ≡ cong f (sym p) ∙ r
remove-loop f g p q trivial r = cong (λ q → cong f (sym p) ∙ (sym (cong f (cong g q)) ∙ r)) trivial
  ∙ cong (cong f (sym p) ∙_) (sym (lUnit r))

prepend : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {a b c : X} {d : Y} (p : a ≡ b) (q : b ≡ c) (r : f a ≡ d)
  → cong f (sym q) ∙ (cong f (sym p) ∙ r) ≡ cong f (sym (p ∙ q)) ∙ r
prepend f p q r = assoc (cong f (sym q)) (cong f (sym p)) r
  ∙ cong (_∙ r) (sym (cong-∙ f (sym q) (sym p)) ∙ cong (cong f) (sym (symDistr p q)))

three : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {a b c d : X} {z : Y} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (k : f a ≡ z)
  → cong f (sym r) ∙ (cong f (sym q) ∙ (cong f (sym p) ∙ k))
    ≡ cong f (sym (p ∙ q ∙ r)) ∙ k
three f p q r k = cong (cong f (sym r) ∙_) (prepend f p q k)
  ∙ prepend f (p ∙ q) r k
  ∙ cong (λ p → cong f (sym p) ∙ k) (sym (assoc p q r))

shift : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y z : X} (h : x ≡ y) (b : y ≡ z) (a : x ≡ z)
  → h ∙ b ≡ a → cong f (sym a) ∙ cong f h ≡ cong f (sym b)
shift f h b a p = sym (cong-∙ f (sym a) h)
  ∙ cong (cong f) (cong (λ q → sym q ∙ h) (sym p)
    ∙ cong (_∙ h) (symDistr h b) ∙ compPathr-cancel h (sym b))
