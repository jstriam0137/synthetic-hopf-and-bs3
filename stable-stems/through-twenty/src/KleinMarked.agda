{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KleinMarked where

-- An equivalence with both axes marked is unique.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Equiv using (equivEq)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import KleinKernel using (Klein)
open IsGroupHom

i j : fst Klein
i = fone , fzero
j = fzero , fone

module Mark {D Y : Group₀} (f : fst Y → fst D)
  (mono : {x y : fst Y} → f x ≡ f y → x ≡ y) (a b : fst D) where
  Pair = Σ[ e ∈ GroupEquiv Klein Y ] (f (fst (fst e) i) ≡ a) × (f (fst (fst e) j) ≡ b)
  private
    module X = GroupStr (snd Y)
    module V = GroupStr (snd D)
    module Compare (p q : Pair) where
      e = fst p
      d = fst q
      Eq : fst Klein → Type₀
      Eq k = fst (fst e) k ≡ fst (fst d) k
      left : Eq i
      left = mono (fst (snd p) ∙ sym (fst (snd q)))
      right : Eq j
      right = mono (snd (snd p) ∙ sym (snd (snd q)))

      all : (k : fst Klein) → Eq k
      all (x , y) = ℤ/2-elim {A = λ l → Eq (l , y)}
        (ℤ/2-elim {A = λ l → Eq (fzero , l)} (pres1 (snd e) ∙ sym (pres1 (snd d))) right y)
        (ℤ/2-elim {A = λ l → Eq (fone , l)} left
          (pres· (snd e) i j ∙ cong₂ X._·_ left right ∙ sym (pres· (snd d) i j)) y) x

  abstract
    unique : isProp Pair
    unique p q = Σ≡Prop (λ _ → isProp× (V.is-set _ _) (V.is-set _ _))
      (GroupEquiv≡ (equivEq (funExt (Compare.all p q))))
