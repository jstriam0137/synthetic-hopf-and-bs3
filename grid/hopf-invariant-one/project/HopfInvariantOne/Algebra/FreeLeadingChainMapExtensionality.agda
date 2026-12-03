{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FreeLeadingChainMapExtensionality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

module Pair (A B C : AbGroup ℓ-zero) (δ : AbGroupHom B A)
  (f g : AbGroupHom (dirProdAb A B) C) where
  private
    module X = AbGroupStr (A .snd)
    module Y = AbGroupStr (B .snd)
    module Z = AbGroupStr (C .snd)
    U : AbGroup ℓ-zero
    U = dirProdAb A B
    module V = AbGroupStr (U .snd)
    split : (x : A .fst) (y : B .fst) → V._+_ (x , Y.0g) (X.0g , y) ≡ (x , y)
    split x y i = X.+IdR x i , Y.+IdL y i
    expand : (h : AbGroupHom U C) (x : A .fst) (y : B .fst) →
      h .fst (x , y) ≡ Z._+_ (h .fst (x , Y.0g)) (h .fst (X.0g , y))
    expand h x y = cong (h .fst) (sym (split x y)) ∙ IsGroupHom.pres· (h .snd) (x , Y.0g) (X.0g , y)

  -- One diagonal family and the unit summand generate the whole group.
  -- No cancellation or characteristic-two axiom is required of the target.
  detects : ((x : A .fst) → f .fst (x , Y.0g) ≡ g .fst (x , Y.0g)) →
    ((y : B .fst) → f .fst (δ .fst y , y) ≡ g .fst (δ .fst y , y)) →
    (z : U .fst) → f .fst z ≡ g .fst z
  detects unit diag (x , y) = expand f x y ∙ cong₂ Z._+_ (unit x) positive ∙ sym (expand g x y)
    where
    u : A .fst
    u = δ .fst y
    positive : f .fst (X.0g , y) ≡ g .fst (X.0g , y)
    positive = GroupTheory.·CancelL (AbGroup→Group C) (f .fst (u , Y.0g))
      (sym (expand f u y) ∙ diag y ∙ expand g u y ∙ cong (λ h → Z._+_ h (g .fst (X.0g , y))) (sym (unit u)))

module Chain (B T : ℕ → AbGroup ℓ-zero)
  (δ : (s : ℕ) → AbGroupHom (B (suc s)) (B s))
  (d : (s : ℕ) → AbGroupHom (dirProdAb (B (suc s)) (B (suc (suc s)))) (dirProdAb (B s) (B (suc s))))
  (∂ : (s : ℕ) → AbGroupHom (T (suc s)) (T s))
  (on-unit : (s : ℕ) (y : B (suc s) .fst) → d s .fst (y , AbGroupStr.0g (B (suc (suc s)) .snd)) ≡ (δ s .fst y , y))
  (f g : (s : ℕ) → AbGroupHom (dirProdAb (B s) (B (suc s))) (T s)) where
  private
    module S (s : ℕ) = AbGroupStr (B s .snd)
    F : ℕ → AbGroup ℓ-zero
    F s = dirProdAb (B s) (B (suc s))
    unit : (s : ℕ) → B s .fst → F s .fst
    unit s x = x , S.0g (suc s)
  OnUnits : Type₀
  OnUnits = (s : ℕ) (x : B s .fst) → f s .fst (unit s x) ≡ g s .fst (unit s x)
  Respects : ((s : ℕ) → AbGroupHom (F s) (T s)) → Type₀
  Respects h = (s : ℕ) (y : B (suc s) .fst) → ∂ s .fst (h (suc s) .fst (unit (suc s) y)) ≡ h s .fst (d s .fst (unit (suc s) y))
  -- Only chain compatibility on suspended units is used.
  complete : Respects f → Respects g → OnUnits → (s : ℕ) (z : F s .fst) → f s .fst z ≡ g s .fst z
  complete fc gc u s = Pair.detects (B s) (B (suc s)) (T s) (δ s) (f s) (g s) (u s) λ y →
    cong (f s .fst) (sym (on-unit s y)) ∙ sym (fc s y) ∙ cong (∂ s .fst) (u (suc s) y) ∙ gc s y ∙ cong (g s .fst) (on-unit s y)
