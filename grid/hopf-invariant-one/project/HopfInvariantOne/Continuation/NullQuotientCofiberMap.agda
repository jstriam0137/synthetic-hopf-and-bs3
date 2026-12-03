{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.NullQuotientCofiberMap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module At {ℓ : Level} {A B C D : Type ℓ} (f : A → B) (g : C → D)
  (z : cofib g) (null : (d : D) → z ≡ inr d) (a : A → C) where
  normal : cofib f → cofib g
  normal = Cof.cofiber-extension f (inl tt) (λ _ → z) (λ x → push (a x) ∙ sym (null (g (a x))))

  private
    cap : (d : D) {w : D} (h : d ≡ w) (p : inl tt ≡ inr d) →
      PathP (λ i → inl tt ≡ null w (~ i)) (p ∙ cong inr h) (p ∙ sym (null d))
    cap d h p = J (λ w h → PathP (λ i → inl tt ≡ null w (~ i))
      (p ∙ cong inr h) (p ∙ sym (null d))) (λ i → p ∙ (λ j → null d (~ (i ∧ j)))) h

  normalizes : (b : B → D) (s : (x : A) → b (f x) ≡ g (a x)) →
    Cof.cofiber-map f g a b s ≡ normal
  normalizes b s = funExt λ { (inl tt) → refl ; (inr y) → sym (null (b y))
    ; (push x j) → λ i → cap (g (a x)) (sym (s x)) (push (a x)) i j }
