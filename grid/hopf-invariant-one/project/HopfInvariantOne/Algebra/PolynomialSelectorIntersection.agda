{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PolynomialSelectorIntersection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _and_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.PolynomialDiagonal as Diagonal

private
  absorb₁ : ∀ a b → a and (a and b) ≡ a and b
  absorb₁ false b = refl
  absorb₁ true b = refl
  absorb₂ : ∀ a b → b and (a and b) ≡ a and b
  absorb₂ false false = refl
  absorb₂ false true = refl
  absorb₂ true false = refl
  absorb₂ true true = refl

module Construction (V : Type) (a b : Diagonal.Construction.P.Monomial V → Bool) where
  module D = Diagonal.Construction V
  module S = D.S
  module P = D.P
  module Left = S.Subset a
  module Right = S.Subset b
  both : P.Monomial → Bool
  both m = a m and b m
  module Both = S.Subset both

  fixed-left : (x : Both.Group .fst) → S.select a .fst (x .fst) ≡ x .fst
  fixed-left x = cong (S.select a .fst) (sym (Both.fixed x)) ∙ D.select-compose a both (x .fst)
    ∙ D.select-cong (λ m → a m and both m) both (λ m → absorb₁ (a m) (b m)) (x .fst) ∙ Both.fixed x

  fixed-right : (x : Both.Group .fst) → S.select b .fst (x .fst) ≡ x .fst
  fixed-right x = cong (S.select b .fst) (sym (Both.fixed x)) ∙ D.select-compose b both (x .fst)
    ∙ D.select-cong (λ m → b m and both m) both (λ m → absorb₂ (a m) (b m)) (x .fst) ∙ Both.fixed x

  to-left : AbGroupHom Both.Group Left.Group
  to-left .fst x = x .fst , cong (Left.discard .fst) (sym (fixed-left x)) ∙ S.complement-annihilates a (x .fst)
  to-left .snd = makeIsGroupHom λ _ _ → kerGroup≡ Left.discard refl

  to-right : AbGroupHom Both.Group Right.Group
  to-right .fst x = x .fst , cong (Right.discard .fst) (sym (fixed-right x)) ∙ S.complement-annihilates b (x .fst)
  to-right .snd = makeIsGroupHom λ _ _ → kerGroup≡ Right.discard refl

  intersect : (x : Left.Group .fst) → Right.discard .fst (x .fst) ≡ D.R.0r → Both.Group .fst
  intersect x right = x .fst , cong (Both.discard .fst) (sym fixed) ∙ S.complement-annihilates both (x .fst)
    where
    fixed : S.select both .fst (x .fst) ≡ x .fst
    fixed = sym (D.select-compose a b (x .fst)) ∙ cong (S.select a .fst) (Right.fixed (x .fst , right)) ∙ Left.fixed x
