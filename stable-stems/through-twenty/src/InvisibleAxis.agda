{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module InvisibleAxis where

-- Image counts across a single detected axis. If a representative
-- already vanishes in the target, dropping that layer costs no factor.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
open IsGroupHom

module At {X Y G : Group₀} (p : GroupHom Y X) (f : GroupHom X G) where
  private module W = GroupStr (snd G)
  g = compGroupHom p f

  abstract
    descend : {n : ℕ} → isSurjective p → ImageBound n (fst g) → ImageBound n (fst f)
    descend sur = image-via (fst f) (fst g) λ x →
      T.map (λ v → fst v , cong (fst f) (snd v)) (sur x)

    remove : {n : ℕ} {L : Group₀} (r : GroupHom X L)
      (ker : (x : fst X) → isInKer r x → isInIm p x) (v : fst X) → isInKer f v →
      ((x : fst X) → isInKer r x ⊎ (fst r x ≡ fst r v)) →
      ImageBound n (fst g) → ImageBound n (fst f)
    remove {L = L} r ker v w cases = image-via (fst f) (fst g) (λ x → decide x (cases x))
      where
      module U = GroupStr (snd X)
      module A = GroupStr (snd L)
      decide : (x : fst X) → isInKer r x ⊎ (fst r x ≡ fst r v) → isInIm g (fst f x)
      decide x (inl a) = T.map (λ t → fst t , cong (fst f) (snd t)) (ker x a)
      decide x (inr a) = T.map (λ t → fst t ,
        cong (fst f) (snd t) ∙ pres· (snd f) x (U.inv v)
          ∙ cong (fst f x W.·_) (presinv (snd f) v ∙ cong W.inv w ∙ sym (W.·IdR _) ∙ W.·InvL _)
          ∙ W.·IdR (fst f x))
        (ker (x U.· U.inv v) (pres· (snd r) _ _ ∙ cong₂ A._·_ a (presinv (snd r) v) ∙ A.·InvR _))
