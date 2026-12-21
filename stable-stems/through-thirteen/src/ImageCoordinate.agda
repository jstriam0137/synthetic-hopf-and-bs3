{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ImageCoordinate where

-- Invert a monomorphism on a homomorphism whose image it contains.
-- The resulting coordinate is a homomorphism, with no choice of lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isMono; GroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open IsGroupHom

module Along {A B C : Group₀} (f : GroupHom A C) (i : GroupHom B C)
  (mono : isMono i) (included : (x : fst A) → isInIm i (fst f x)) where
  private
    module X = GroupStr (snd C)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd A)
    value : (x : fst A) → fiber (fst i) (fst f x)
    value x = T.rec (λ u v → Σ≡Prop (λ _ → X.is-set _ _)
      (mono {fst u} {fst v} (snd u ∙ sym (snd v)))) (idfun _) (included x)

  coefficient : GroupHom A B
  fst coefficient x = fst (value x)
  snd coefficient = makeIsGroupHom (λ x y → mono
    {fst (value (x Z.· y))} {fst (value x) Y.· fst (value y)}
    (snd (value (x Z.· y)) ∙ pres· (snd f) x y
      ∙ cong₂ X._·_ (sym (snd (value x))) (sym (snd (value y)))
      ∙ sym (pres· (snd i) (fst (value x)) (fst (value y)))))

  abstract
    factor : (x : fst A) → fst i (fst coefficient x) ≡ fst f x
    factor x = snd (value x)

    read : (x : fst A) (y : fst B) → fst f x ≡ fst i y → fst coefficient x ≡ y
    read x y p = mono {fst coefficient x} {y} (factor x ∙ p)
