{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaFirstFactor where

-- The inclusion ⟨fa,g,h⟩ ⊆ ⟨f,ag,h⟩ with explicit nullhomotopies.
-- Fixing the first nullhomotopy need only leave the smaller
-- indeterminacy (fa)·[ΣA,C], even in the larger bracket.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; assoc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as V

module At {A B C D E : Pointed₀} (f : D →∙ E) (a : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  module L = Toda.Bracket (f ∘∙ a) g h
  module R = Toda.Bracket f (a ∘∙ g) h
  module Diffs = V.For (f ∘∙ a) g h

  left : L.LeftNull → R.LeftNull
  left p = sym (∘∙-assoc f a g) ∙ p

  right : L.RightNull → R.RightNull
  right q = ∘∙-assoc a g h ∙ cong (a ∘∙_) q ∙ snd (post∘∙ A a)

  private
    abstract
      loop : (p : L.LeftNull) (q : L.RightNull) (x : typ A) →
        R.loop (left p) (right q) x ≡ L.loop p q x
      loop p q x = cong₂ _∙_ (cong sym same-left)
        (cong (_∙ snd f) (cong (cong (fst f)) same-right
          ∙ cong-∙ (fst f) (cong (fst a) (cong ev q)) (snd a))
          ∙ sym (assoc _ _ (snd f)))
        where
        ev : (A →∙ C) → typ C
        ev t = fst t x
        read : (A →∙ D) → typ D
        read t = fst t x
        same-left : Path (fst f (fst a (fst g (fst h x))) ≡ pt E)
          (λ i → fst (left p i) (fst h x)) (λ i → fst (p i) (fst h x))
        same-left = cong-∙ (λ t → fst t (fst h x)) (sym (∘∙-assoc f a g)) p
          ∙ sym (lUnit _)
        same-right : (λ i → fst (right q i) x) ≡ cong (fst a) (λ i → fst (q i) x) ∙ snd a
        same-right = cong-∙ read (∘∙-assoc a g h) (cong (a ∘∙_) q ∙ snd (post∘∙ A a))
          ∙ sym (lUnit _) ∙ cong-∙ read (cong (a ∘∙_) q) (snd (post∘∙ A a))

  abstract
    representative : (p : L.LeftNull) (q : L.RightNull) →
      R.representative (left p) (right q) ≡ L.representative p q
    representative p q = ΣPathP (funExt eq , refl)
      where
      eq : (x : Susp (typ A)) → fst (R.representative (left p) (right q)) x
        ≡ fst (L.representative p q) x
      eq north = refl
      eq south = refl
      eq (merid x i) j = loop p q x j i

    include : (x : L.Classes) → L.Member x → R.Member x
    include x = T.map (λ { ((p , q) , e) →
      (left p , right q) , cong ST.∣_∣₂ (representative p q) ∙ e })

  module Fixed (p : L.LeftNull) (qs : T.∥ L.RightNull ∥₁)
    (kills : (v : Susp∙ (typ A) →∙ C) →
      ST.∣ (f ∘∙ a) ∘∙ v ∣₂ ≡ ST.∣ const∙ (Susp∙ (typ A)) E ∣₂) where
    abstract
      same : (q r : L.RightNull) → L.value (p , q) ≡ L.value (p , r)
      same q r = Diffs.right-variation p q r (kills (Diffs.right-difference q r))

    value : L.Classes
    value = T.rec→Set ST.squash₂ (λ q → L.value (p , q)) same qs

    abstract
      computes : (q : L.RightNull) → value ≡ L.value (p , q)
      computes q = cong (T.rec→Set ST.squash₂ (λ r → L.value (p , r)) same)
        (T.squash₁ qs T.∣ q ∣₁)

      member : L.Member value
      member = T.map (λ q → (p , q) , sym (computes q)) qs

      larger : R.Member value
      larger = include value member
