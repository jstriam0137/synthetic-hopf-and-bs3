{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.GradedAbelianTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)

module At (A : ℕ → AbGroup ℓ-zero) {i : ℕ} where
  private
    pres : {j : ℕ} (p : i ≡ j) (x y : A i .fst) → let f = subst (λ l → A l .fst) p in
      f (AbGroupStr._+_ (A i .snd) x y) ≡ AbGroupStr._+_ (A j .snd) (f x) (f y)
    pres = J (λ j p → (x y : A i .fst) → let f = subst (λ l → A l .fst) p in
      f (AbGroupStr._+_ (A i .snd) x y) ≡ AbGroupStr._+_ (A j .snd) (f x) (f y))
      (λ x y → substRefl _ ∙ sym (cong₂ (AbGroupStr._+_ (A i .snd)) (substRefl x) (substRefl y)))
  hom : {j : ℕ} → i ≡ j → AbGroupHom (A i) (A j)
  hom p = subst (λ l → A l .fst) p , makeIsGroupHom (pres p)

