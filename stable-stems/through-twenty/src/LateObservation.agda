{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LateObservation where

-- An element annihilated by 2 cannot lie in the image of a
-- 2-divisible group if the target has no infinitely divisible
-- involutions. This suffices at the last nonzero observation.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm)
open import DyadicPowers using (module Op)
open import SeparatedQuotients using (onto; natural)
open import TowerPrimary using (Reduced)

module At {A B : Group₀} (f : GroupHom B A) (d : Op.Halves B) where
  abstract
    cancel : Reduced A → (x : fst A) → Op.twice A x ≡ Op.1g A → isInIm f x → x ≡ Op.1g A
    cancel r x e h = r x e (λ n → T.rec T.squash₁ (λ v →
      T.map (λ w → fst f (fst w) , sym (natural f n (fst w)) ∙ cong (fst f) (snd w) ∙ snd v)
        (onto B d n (fst v))) h)
