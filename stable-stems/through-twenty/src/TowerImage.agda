{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerImage where

-- Image bounds read on successive stages of a tower. A homomorphism
-- killing fourfold multiples kills a twice-divisible image, and one
-- detected representative then suffices for an index-two step.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import DyadicPowers using (module Op)
open IsGroupHom

Zero : {G H : Group₀} → GroupHom G H → Type
Zero {G} f = (x : fst G) → isInKer f x

Four : {G H : Group₀} → GroupHom G H → Type
Four {G} f = (x : fst G) → isInKer f (Op.twice G (Op.twice G x))

module Through {X Y G : Group₀} (p : GroupHom Y X) (f : GroupHom X G) where
  private module W = GroupStr (snd G)
  g = compGroupHom p f

  abstract
    inherit : Four f → Four g
    inherit h v = cong (fst f)
      (pres· (snd p) _ _ ∙ cong (Op.twice X) (pres· (snd p) v v)) ∙ h _

    lift-zero : Zero g → (x : fst X) → isInIm p x → isInKer f x
    lift-zero z x = T.rec (W.is-set _ _) (λ t → cong (fst f) (sym (snd t)) ∙ z (fst t))

    descend : isSurjective p → Zero g → Zero f
    descend onto z x = lift-zero z x (onto x)

  module Axis {L : Group₀} (r : GroupHom X L)
    (ker : (x : fst X) → isInKer r x → isInIm p x) where
    private module U = GroupStr (snd X)
    private module A = GroupStr (snd L)
    abstract
      descend-one : Zero g → (v : fst X) → isInKer f v →
        ((x : fst X) → isInKer r x ⊎ (fst r x ≡ fst r v)) → Zero f
      descend-one z v w cases x = decide (cases x)
        where
        decide : isInKer r x ⊎ (fst r x ≡ fst r v) → isInKer f x
        decide (inl a) = lift-zero z x (ker x a)
        decide (inr a) = GroupTheory.·CancelR G (W.inv (fst f v))
          (sym (cong (fst f x W.·_) (presinv (snd f) v))
            ∙ sym (pres· (snd f) x (U.inv v))
            ∙ lift-zero z _ (ker (x U.· U.inv v)
                (pres· (snd r) _ _ ∙ cong₂ A._·_ a (presinv (snd r) v) ∙ A.·InvR _))
            ∙ sym (W.·InvR (fst f v)) ∙ cong (W._· W.inv (fst f v)) w)

abstract
  terminal : {X G : Group₀} (f : GroupHom X G) → Four f → Op.Halves X → Zero f
  terminal {X = X} {G = G} f h div x = T.rec (GroupStr.is-set (snd G) _ _)
    (λ u → T.rec (GroupStr.is-set (snd G) _ _) (λ v → cong (fst f)
      (sym (snd u) ∙ cong (Op.twice X) (sym (snd v))) ∙ h (fst v)) (div (fst u))) (div x)
