{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.RelativeVertexNormalization where
-- Elementary rules for a *fixed-side* square and for pasting such
-- squares vertically. Index transport is explicit throughout.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ)

read : ∀ {ℓ} {A : Type ℓ} {a b c d : A} (l : a ≡ c) (r : b ≡ d)
  (p : a ≡ b) (q : c ≡ d) → PathP (λ t → l t ≡ r t) p q → sym l ∙∙ p ∙∙ r ≡ q
read l r p q = transport (PathP≡doubleCompPathˡ l p q r)

stack : ∀ {ℓ} {A : Type ℓ} {a b c d e f : A}
  (l : a ≡ c) (r : b ≡ d) (l' : c ≡ e) (r' : d ≡ f)
  (p : a ≡ b) (q : c ≡ d) (s : e ≡ f)
  → PathP (λ t → l t ≡ r t) p q → PathP (λ t → l' t ≡ r' t) q s
  → PathP (λ t → (l ∙ l') t ≡ (r ∙ r') t) p s
stack l r l' r' p q s H K t j = ((λ v → H v j) ∙ (λ v → K v j)) t

fix-input : ∀ {ℓ} {X : Type ℓ} {a b c d : X} (l : a ≡ c) (r : b ≡ d)
  {p p' : a ≡ b} {q : c ≡ d} → p ≡ p' → PathP (λ t → l t ≡ r t) p' q
  → PathP (λ t → l t ≡ r t) p q
fix-input l r {q = q} e sq = subst (λ p → PathP (λ t → l t ≡ r t) p q) (sym e) sq
