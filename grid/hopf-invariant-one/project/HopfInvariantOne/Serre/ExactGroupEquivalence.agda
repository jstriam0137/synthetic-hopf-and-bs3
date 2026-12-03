{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.ExactGroupEquivalence where

-- Two adjacent exactness assertions with zero outer groups give an
-- equivalence of the actual middle group map.  Only mere image witnesses
-- are eliminated, into the set-level kernel equality.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Comparison.GroupTools using (Bijective; bijective-equiv)

module Construction {ℓ : Level} {L A B R : Group ℓ}
  (incoming : GroupHom L A) (middle : GroupHom A B) (outgoing : GroupHom B R)
  (left-exact : (a : A .fst) → isInKer middle a → isInIm incoming a)
  (right-exact : (b : B .fst) → isInKer outgoing b → isInIm middle b)
  (left-zero : isContr (L .fst)) (right-zero : isContr (R .fst)) where

  injective : isInjective middle
  injective a null = PT.rec (GroupStr.is-set (A .snd) _ _)
    (λ (l , image) → sym image
      ∙ cong (incoming .fst)
          (sym (left-zero .snd l) ∙ left-zero .snd (GroupStr.1g (L .snd)))
      ∙ IsGroupHom.pres1 (incoming .snd))
    (left-exact a null)

  surjective : isSurjective middle
  surjective b = right-exact b
    (sym (right-zero .snd (outgoing .fst b)) ∙ right-zero .snd (GroupStr.1g (R .snd)))

  bijective : Bijective middle
  bijective = injective , surjective

  equivalence : GroupEquiv A B
  equivalence = (middle .fst , bijective-equiv middle bijective) , middle .snd
