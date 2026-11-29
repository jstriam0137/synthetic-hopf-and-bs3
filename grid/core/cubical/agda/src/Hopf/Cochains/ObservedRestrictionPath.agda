{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.ObservedRestrictionPath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)

abstract
  mappedComposite : ∀ {ℓA ℓB} (A : Type ℓA) (B : Type ℓB)
    (f : A → B) (a b c d : A)
    (left : a ≡ b) (middle : a ≡ c) (right : c ≡ d) →
    cong f ((sym left ∙ middle) ∙ right) ≡
    ((sym (cong f left) ∙ cong f middle) ∙ cong f right)
  mappedComposite A B f a b c d left middle right =
    cong-∙ f (sym left ∙ middle) right
      ∙ cong (λ p → p ∙ cong f right) (cong-∙ f (sym left) middle)

  changeStart : ∀ {ℓ} (A : I → Type ℓ) (a a' : A i0) (b : A i1) →
    a ≡ a' → PathP A a' b → PathP A a b
  changeStart A a a' b p q =
    toPathP (cong (transport (λ i → A i)) p ∙ fromPathP q)
