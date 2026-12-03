{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BoundedRowRegrading where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base

module At (A B : ℕ → AbGroup ℓ-zero) (w : ℕ) (f : (t : ℕ) → t ≤ w → AbGroupHom (A t) (B t)) where
  natural : {i j : ℕ} (p : i ≡ j) (b : i ≤ w) (c : j ≤ w) (x : A i .fst) →
    f j c .fst (subst (λ t → A t .fst) p x) ≡ subst (λ t → B t .fst) p (f i b .fst x)
  natural {i} p = J (λ j p → (b : i ≤ w) (c : j ≤ w) (x : A i .fst) →
    f j c .fst (subst (λ t → A t .fst) p x) ≡ subst (λ t → B t .fst) p (f i b .fst x))
    (λ b c x → cong (f i c .fst) (substRefl {B = λ t → A t .fst} x) ∙ cong (λ q → f i q .fst x) (isProp≤ c b)
      ∙ sym (substRefl {B = λ t → B t .fst} (f i b .fst x))) p

module Absolute (A B : ℕ → AbGroup ℓ-zero) (f : (t : ℕ) → AbGroupHom (A t) (B t)) where
  natural : {i j : ℕ} (p : i ≡ j) (x : A i .fst) →
    f j .fst (subst (λ t → A t .fst) p x) ≡ subst (λ t → B t .fst) p (f i .fst x)
  natural {i} p x = J (λ j p → f j .fst (subst (λ t → A t .fst) p x) ≡ subst (λ t → B t .fst) p (f i .fst x))
    (cong (f i .fst) (substRefl {B = λ t → A t .fst} x) ∙ sym (substRefl {B = λ t → B t .fst} (f i .fst x))) p
