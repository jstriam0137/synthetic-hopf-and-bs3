{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteBinaryExtensions where

-- A homomorphism from a group with surjective doubling vanishes
-- through any finite sequence of extensions by groups of exponent two.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import DyadicPowers using (module Op)
open import TowerImage using (Zero)
open IsGroupHom

Two : Group₀ → Type
Two G = (x : fst G) → Op.twice G x ≡ Op.1g G

Reduced : Group₀ → Type₁
Reduced G = {H : Group₀} → Op.Halves H → (f : GroupHom H G) → Zero f

abstract
  start : {G : Group₀} → Two G → Reduced G
  start {G} h div f x = T.rec (Op.is-set G _ _) (λ t →
    cong (fst f) (sym (snd t)) ∙ pres· (snd f) _ _ ∙ h _) (div x)

  next : {G H : Group₀} (p : GroupHom H G) →
    ((x : fst H) → isInKer p x → Op.twice H x ≡ Op.1g H) → Reduced G → Reduced H
  next {G} {H} p step h div f x = T.rec (Op.is-set H _ _) (λ t →
    cong (fst f) (sym (snd t)) ∙ pres· (snd f) _ _
      ∙ step _ (h div (compGroupHom f p) (fst t))) (div x)

  zero : {G : Group₀} → Reduced G → Op.Halves G → (x : fst G) → x ≡ Op.1g G
  zero {G} h d = h d idGroupHom

  last : {G H : Group₀} (p : GroupHom H G) →
    ((x : fst G) → isInIm p (Op.twice G x)) → ((y : fst H) → y ≡ Op.1g H) → Two G
  last {G} p double z x = T.rec (Op.is-set G _ _) (λ t →
    sym (snd t) ∙ cong (fst p) (z (fst t)) ∙ pres1 (snd p)) (double x)
