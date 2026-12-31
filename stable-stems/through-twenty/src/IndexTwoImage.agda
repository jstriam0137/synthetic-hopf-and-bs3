{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IndexTwoImage where

-- A map onto a group with two distinct nonidentity elements
-- cannot vanish after restriction to a subgroup of index at most two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import TowerImage using (Zero; module Through)
open IsGroupHom

Wide : Group₀ → Type
Wide G = Σ[ a ∈ fst G ] Σ[ b ∈ fst G ]
  (¬ (a ≡ GroupStr.1g (snd G))) × (¬ (b ≡ GroupStr.1g (snd G))) × (¬ (a ≡ b))

module Axis {X Y G L : Group₀} (p : GroupHom Y X) (f : GroupHom X G) (r : GroupHom X L)
  (ker : (x : fst X) → isInKer r x → isInIm p x)
  (dichotomy : (v : fst X) → ¬ isInKer r v →
    (x : fst X) → isInKer r x ⊎ (fst r x ≡ fst r v)) where
  private
    module A = GroupStr (snd X)
    module B = GroupStr (snd G)
    module C = GroupStr (snd L)

  abstract
    visible : Wide G → isSurjective f → ¬ Zero (compGroupHom p f)
    visible (a , b , u , v , d) onto z = T.rec Empty.isProp⊥ (λ i →
      T.rec Empty.isProp⊥ (λ j → d (sym (snd i)
        ∙ compare (fst i) (fst j) (λ e → u (sym (snd i) ∙ e)) (λ e → v (sym (snd j) ∙ e))
        ∙ snd j)) (onto b)) (onto a)
      where
      zero : (x : fst X) → isInKer r x → isInKer f x
      zero x h = Through.lift-zero p f z x (ker x h)

      compare : (x y : fst X) → ¬ isInKer f x → ¬ isInKer f y → fst f x ≡ fst f y
      compare x y h k = split (dichotomy y (λ e → k (zero y e)) x)
        where
        split : isInKer r x ⊎ (fst r x ≡ fst r y) → fst f x ≡ fst f y
        split (inl a) = Empty.rec (h (zero x a))
        split (inr a) = GroupTheory.·CancelR G (B.inv (fst f y))
          (sym (cong (fst f x B.·_) (presinv (snd f) y)) ∙ sym (pres· (snd f) x (A.inv y))
            ∙ zero _ (pres· (snd r) x (A.inv y) ∙ cong₂ C._·_ a (presinv (snd r) y) ∙ C.·InvR _)
            ∙ sym (B.·InvR (fst f y)))
