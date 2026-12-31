{-# OPTIONS --safe --cubical --guardedness #-}
module BoundaryInjection where

-- A boundary map out of at most n elements is injective once its
-- image contains n distinct marked elements. Only a finite family
-- of lifts is needed, with no equality decision on the codomain.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInjective)
open import StemThree.FiniteFamilyBound using (Bound)
import FullFiniteImage

module At {n : ℕ} {X Y : Group₀} (d : GroupHom X Y) (small : Bound n (fst X))
  (f : Fin n → fst Y) (mono : {i j : Fin n} → f i ≡ f j → i ≡ j)
  (hit : (i : Fin n) → isInIm d (f i)) where
  private
    module A = GroupStr (snd X)
    module V = FullFiniteImage.At {n = n} (fst d) A.is-set small (f , mono) hit

  abstract
    injective : isInjective d
    injective x t = V.injective x A.1g (t ∙ sym (IsGroupHom.pres1 (snd d)))
