{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ConnectedEvaluation where

-- Three steps of the exact sequence of components. A single
-- connected fibre over the chosen point suffices for the first two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Functions.Surjection using (isSurjection)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import ColumnShift using (Connected; Component)

module At {A B : Type} (f : A → B) (a : A) where
  F = fiber f (f a)
  private
    path : {X : Type} (c : Connected X) (x y : X) → T.∥ x ≡ y ∥₁
    path c x y = Iso.fun S.PathIdTrunc₀Iso (isContr→isProp c S.∣ x ∣₂ S.∣ y ∣₂)
  abstract
    total : Connected B → Connected F → Connected A
    total c e = S.∣ a ∣₂ , S.elim (λ _ → isProp→isSet (S.squash₂ _ _))
      (λ x → T.rec (S.squash₂ _ _) (λ p → cong (S.map fst)
        (isContr→isProp e S.∣ a , refl ∣₂ S.∣ x , p ∣₂)) (path c (f x) (f a)))

    loops : Connected (a ≡ a) → Connected F → Connected (f a ≡ f a)
    loops c e = S.∣ refl ∣₂ , S.elim (λ _ → isProp→isSet (S.squash₂ _ _)) λ p →
      T.rec (S.squash₂ _ _) (λ q → T.rec (S.squash₂ _ _)
        (λ t → cong S.∣_∣₂ (subst (λ r → PathP (λ i → f (r i) ≡ f a) refl p)
          t (λ i → snd (q i)))) (path c (cong fst q) refl))
        (path e (a , refl) (a , p))

    base : isSurjection f → Connected A → Connected B
    base onto c = S.∣ f a ∣₂ , S.elim (λ _ → isProp→isSet (S.squash₂ _ _)) λ y →
      T.rec (S.squash₂ _ _) (λ { (x , p) → cong (S.map f)
        (isContr→isProp c S.∣ a ∣₂ S.∣ x ∣₂) ∙ cong S.∣_∣₂ p }) (onto y)

    fibre : Connected A → Component (cong {x = a} {y = a} f) → Connected F
    fibre c r = S.∣ a , refl ∣₂ , S.elim (λ _ → isProp→isSet (S.squash₂ _ _))
      (λ { (x , p) → T.rec (S.squash₂ _ _) (λ q → reach x q p) (path c a x) })
      where
      include : F → S.∥ F ∥₂
      include z = S.∣ z ∣₂
      translate : (p : f a ≡ f a) → include (a , refl) ≡ include (a , p)
      translate p = S.elim {B = λ z → S.map (cong f) z ≡ S.∣ p ∣₂ → include (a , refl) ≡ include (a , p)} (λ z → isProp→isSet (isPropΠ (λ _ → S.squash₂ _ _)))
        (λ q t → T.rec (S.squash₂ _ _) (λ w → cong S.∣_∣₂
          (ΣPathP (sym q , toPathP (fromPathP (λ i j → f (q ((~ i) ∨ j))) ∙ w))))
          (Iso.fun S.PathIdTrunc₀Iso t)) (invEq e S.∣ p ∣₂) (secEq e S.∣ p ∣₂)
        where
        e : S.∥ a ≡ a ∥₂ ≃ S.∥ f a ≡ f a ∥₂
        e = S.map (cong f) , r
      reach : (x : A) → a ≡ x → (p : f x ≡ f a) → include (a , refl) ≡ include (x , p)
      reach x q = J (λ y _ → (p : f y ≡ f a) → include (a , refl) ≡ include (y , p)) translate q
