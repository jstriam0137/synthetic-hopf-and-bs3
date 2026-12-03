{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.PasteOverlapFaces where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

-- All four vertical boundary paths of the input squares enter the
-- output. The intermediate path comparison is retained on both sides.
paste : ∀ {ℓ} {Z : Type ℓ} (S T : I → I → Z)
  (p : (s : I) → S i1 s ≡ T i0 s)
  → PathP (λ t → ((λ i → S i i0) ∙ p i0 ∙ (λ i → T i i0)) t
                ≡ ((λ i → S i i1) ∙ p i1 ∙ (λ i → T i i1)) t)
    (λ s → S i0 s) (λ s → T i1 s)
paste S T p t s = ((λ i → S i s) ∙ p s ∙ (λ i → T i s)) t

erase : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} (f : X → Y)
  {a : Y} {x : X} (c : a ≡ f x) (p : x ≡ x) → p ≡ refl → c ∙ cong f p ≡ c
erase f c p h = cong (λ q → c ∙ cong f q) h ∙ sym (rUnit c)
