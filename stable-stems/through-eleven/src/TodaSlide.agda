{-# OPTIONS --safe --cubical --guardedness #-}
module TodaSlide where

-- The inclusion ⟨fa,g,h⟩ ⊆ ⟨f,ag,h⟩ holds for arbitrary pointed
-- maps. It transports both defining nullhomotopies, without choosing
-- a nullhomotopy of the middle composite afresh.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; assoc; cong-∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import HigherStems.Toda as Toda

module Left {A B C D E : Pointed₀}
  (f : D →∙ E) (a : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  module Source = Toda.Bracket (f ∘∙ a) g h
  module Target = Toda.Bracket f (a ∘∙ g) h

  left-null : Source.LeftNull → Target.LeftNull
  left-null p = sym (∘∙-assoc f a g) ∙ p

  right-null : Source.RightNull → Target.RightNull
  right-null q = ∘∙-assoc a g h ∙ cong (a ∘∙_) q ∙ snd (post∘∙ A a)

  private
    module With (p : Source.LeftNull) (q : Source.RightNull) (x : typ A) where
      y = fst h x
      P : fst f (fst a (fst g y)) ≡ pt E
      P i = fst (p i) y
      Q : fst g y ≡ pt C
      Q i = fst (q i) x

      first : (λ i → fst (left-null p i) y) ≡ P
      first = cong-∙ (λ m → fst m y) (sym (∘∙-assoc f a g)) p ∙ sym (lUnit P)

      second : (λ i → fst (right-null q i) x) ≡ cong (fst a) Q ∙ snd a
      second = cong-∙ (λ m → fst m x) (∘∙-assoc a g h)
          (cong (a ∘∙_) q ∙ snd (post∘∙ A a))
        ∙ cong (refl ∙_) (cong-∙ (λ m → fst m x) (cong (a ∘∙_) q) (snd (post∘∙ A a)))
        ∙ sym (lUnit (cong (fst a) Q ∙ snd a))

      loops : Target.loop (left-null p) (right-null q) x ≡ Source.loop p q x
      loops = cong₂ (λ u v → sym u ∙ cong (fst f) v ∙ snd f) first second
        ∙ cong (sym P ∙_) (cong (_∙ snd f) (cong-∙ (fst f) (cong (fst a) Q) (snd a))
          ∙ sym (assoc _ _ _))

  abstract
    representative : (p : Source.LeftNull) (q : Source.RightNull) →
      Target.representative (left-null p) (right-null q) ≡ Source.representative p q
    representative p q = ΣPathP (funExt compare , refl)
      where
      compare : (x : Susp (typ A)) →
        fst (Target.representative (left-null p) (right-null q)) x ≡
          fst (Source.representative p q) x
      compare north = refl
      compare south = refl
      compare (merid x i) j = With.loops p q x j i

    member : (x : Source.Classes) → Source.Member x → Target.Member x
    member x = T.map λ { ((p , q) , e) →
      (left-null p , right-null q) , cong ∣_∣₂ (representative p q) ∙ e }

    -- The factored middle map need only represent the desired class.
    middle : (b : B →∙ D) → ∣ a ∘∙ g ∣₂ ≡ ∣ b ∣₂ → (x : Source.Classes) →
      Source.Member x → Toda.Bracket.Member f b h x
    middle b path x m = T.rec T.squash₁
      (λ p → subst (λ u → Toda.Bracket.Member f u h x) p (member x m))
      (Iso.fun ST.PathIdTrunc₀Iso path)
