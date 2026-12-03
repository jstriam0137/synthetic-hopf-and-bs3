{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.CochainFixedEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (Σ≡Prop)

module At {A B : Type₀} (a-set : isSet A) (b-set : isSet B) (E : A ≃ B)
  (p : A → A) (q : B → B) (commute : ∀ x → q (E .fst x) ≡ E .fst (p x)) where
  fixed : Iso (Σ[ x ∈ A ] p x ≡ x) (Σ[ y ∈ B ] q y ≡ y)
  Iso.fun fixed (x , e) = E .fst x , commute x ∙ cong (E .fst) e
  Iso.inv fixed (y , e) = x , sym (retEq E (p x)) ∙ cong (invEq E) (sym (commute x) ∙ cong q (secEq E y) ∙ e)
    where x = invEq E y
  Iso.sec fixed (y , e) = Σ≡Prop (λ _ → b-set _ _) (secEq E y)
  Iso.ret fixed (x , e) = Σ≡Prop (λ _ → a-set _ _) (retEq E x)
