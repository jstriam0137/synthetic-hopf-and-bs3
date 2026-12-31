{-# OPTIONS --safe --cubical --guardedness #-}
module TodaMatrix where

-- A representative of the difference of two Toda symbols even
-- when the last two composites agree without being null themselves.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
import Cubical.HITs.SetTruncation as ST

module Pair {A B C D X : Pointed₀} (d : B →∙ A)
  (f : C →∙ B) (g : D →∙ B) (b : X →∙ C) (c : X →∙ D) where
  Left Right Match : Type₀
  Left = d ∘∙ f ≡ const∙ C A
  Right = d ∘∙ g ≡ const∙ D A
  Match = f ∘∙ b ≡ g ∘∙ c

  loop : Left → Right → Match → (x : typ X) → pt A ≡ pt A
  loop p q t x = sym (λ i → fst (p i) (fst b x))
    ∙ cong (fst d) (λ i → fst (t i) x) ∙ (λ i → fst (q i) (fst c x))

  representative : Left → Right → Match → Susp∙ (typ X) →∙ A
  fst (representative p q t) north = pt A
  fst (representative p q t) south = pt A
  fst (representative p q t) (merid x i) = loop p q t x i
  snd (representative p q t) = refl

  Classes = ST.∥ Susp∙ (typ X) →∙ A ∥₂
  value : Left → Right → Match → Classes
  value p q t = ST.∣ representative p q t ∣₂

  import Cubical.HITs.PropositionalTruncation as T
  Member : Classes → Type₀
  Member x = T.∥ Σ[ p ∈ Left ] Σ[ q ∈ Right ] Σ[ t ∈ Match ] value p q t ≡ x ∥₁

  from-choices : (p : Left) (q : Right) (t : Match) → Member (value p q t)
  from-choices p q t = T.∣ p , q , t , refl ∣₁
