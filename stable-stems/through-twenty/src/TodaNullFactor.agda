{-# OPTIONS --safe --cubical --guardedness #-}
module TodaNullFactor where

-- The bracket with zero left entry factors through the suspended
-- right entry. The chosen track gives the intermediate map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open S using (∣_∣₂)

import HigherStems.Toda as Toda

import HigherStems.TodaNullVariation as Variation

module At {A B C E : Pointed₀} (g : B →∙ C) (h : A →∙ B) where
    module J = Variation.Adjunct B E
    module Z = Toda.Bracket (const∙ C E) g h
    r : Z.LeftNull
    r = ΣPathP (refl , sym (rUnit refl))

    module Entry (p : Z.LeftNull) (q : Z.RightNull) where
      k = J.map (sym p ∙ r)

      abstract
        path : k ∘∙ suspFun∙ (fst h) ≡ Z.representative p q
        path = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) j → on x j i })
          , sym (rUnit refl))
          where
          on : (x : typ A) → (λ i → fst ((sym p ∙ r) i) (fst h x)) ≡ Z.loop p q x
          on x = cong-∙ (λ m → fst m (fst h x)) (sym p) r
            ∙ cong (sym (λ i → fst (p i) (fst h x)) ∙_) (rUnit refl)

    abstract
      factor : (x : Z.Classes) → Z.Member x →
        T.∥ Σ[ k ∈ (Susp∙ (typ B) →∙ E) ] ∣ k ∘∙ suspFun∙ (fst h) ∣₂ ≡ x ∥₁
      factor x = T.map λ { ((p , q) , e) → Entry.k p q , cong ∣_∣₂ (Entry.path p q) ∙ e }
