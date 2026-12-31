{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackSubspace where

-- Measuring the ambiguity of a path by an additive subgroup of
-- cohomology. The endpoints need not be pointed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import AdamsTerms using (H; module At)
open IsGroupHom

import EMTrackClass

module Over (k : ℕ) (X : Pointed₀) where
  module D = EMTrackClass.At ℤ/2 k
  open D using (B; n)
  open D.On X
  module V = AbGroupStr (snd (H X n))
  abstract
    reverse : {f g : typ X → B} (p q : Track f g) → difference q p ≡ difference p q
    reverse p q = sym (V.+IdL b) ∙ cong (V._+ b) (sym (At.red-two X n a))
      ∙ sym (V.+Assoc a a b) ∙ cong (a V.+_) (sym (sum p q p) ∙ zero p) ∙ V.+IdR a
      where
      a b : fst (H X n)
      a = difference p q
      b = difference q p

  module Bound (P : fst (H X n) → Type)
      (plus : (x y : fst (H X n)) → P x → P y → P (x V.+ y)) where
    Related : {f g : typ X → B} → Track f g → Track f g → Type
    Related p q = P (difference p q)

    abstract
      back : {f g : typ X → B} (p q : Track f g) → Related p q → Related q p
      back p q = subst P (sym (reverse p q))

      trans : {f g : typ X → B} (p q r : Track f g) → Related p q → Related q r → Related p r
      trans p q r x y = subst P (sym (sum p q r)) (plus (difference p q) (difference q r) x y)

      left : {f g h : typ X → B} (t : Track f g) (p q : Track g h) → Related p q →
        Related (λ x → t x ∙ p x) (λ x → t x ∙ q x)
      left t p q = subst P (sym (before t p q))

      right : {f g h : typ X → B} (p q : Track f g) (t : Track g h) → Related p q →
        Related (λ x → p x ∙ t x) (λ x → q x ∙ t x)
      right p q t = subst P (sym (after p q t))

      across : {f g h : typ X → B} (p q : Track f g) (r s : Track g h) →
        Related p q → Related r s → Related (λ x → p x ∙ r x) (λ x → q x ∙ s x)
      across p q r s a b = trans (λ x → p x ∙ r x) (λ x → q x ∙ r x) (λ x → q x ∙ s x)
        (right p q r a) (left q r s b)

      compare : {f g h : typ X → B} (p q : Track f h) (r s : Track g h) (t : Track f g) →
        Related (λ x → t x ∙ s x) q → Related p q → Related r s → Related p (λ x → t x ∙ r x)
      compare p q r s t a b c =
        trans p q (λ x → t x ∙ r x) b
          (back (λ x → t x ∙ r x) q (trans (λ x → t x ∙ r x) (λ x → t x ∙ s x) q (left t r s c) a))
