{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ColumnShift where

-- Mapping a fibre comparison to a square of strict pullbacks avoids
-- any convention about the order of the two loop coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; isoToEquiv; invIso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
open import PointedEmbedding using (based)
open import RelativePaths using (Second)

Component : {A B : Type} (f : A → B) → Type
Component f = isEquiv (S.map f)

Connected : Type → Type
Connected A = isContr S.∥ A ∥₂

module _ {A B : Type} where
  abstract
    by-equiv : (f : A → B) → isEquiv f → Component f
    by-equiv f e = isoToIsEquiv (S.setTruncIso (equivToIso (f , e)))

module _ {A B : Type} where
  abstract
    chain : {C : Type} (g : B → C) (f : A → B) → Component g → Component f → Component (λ x → g (f x))
    chain g f u v = subst isEquiv (funExt (S.elim (λ _ → isProp→isSet (S.squash₂ _ _))
      (λ _ → refl))) (snd (compEquiv (S.map f , v) (S.map g , u)))

    cancel : {C : Type} (g : B → C) (f : A → B) → Component (λ x → g (f x)) → isEquiv g → Component f
    cancel g f u e = lCancelIsEquiv (S.map g) (S.map f)
      (subst isEquiv (funExt (S.elim (λ _ → isProp→isSet (S.squash₂ _ _))
        (λ _ → refl))) u) (by-equiv g e)

    image : (f : A → B) → Component f → isSet A → isEquiv (λ a → S.∣ f a ∣₂)
    image f e a = snd (compEquiv (isoToEquiv (invIso (S.setTruncIdempotentIso a))) (S.map f , e))

module _ {A : Type} where
  abstract
    move : (c : Connected A) (a : A) (P : A → Type) (p : (x : A) → isProp (P x))
      → P a → (x : A) → P x
    move c a P p s x = T.rec (p x) (λ q → subst P q s)
      (Iso.fun S.PathIdTrunc₀Iso (isContr→isProp c S.∣ a ∣₂ S.∣ x ∣₂))

module _ {A B : Type} where
  One : (f : A → B) → A → Type
  One f a = Component (cong {x = a} {y = a} f)

  Two : (f : A → B) → A → Type
  Two f a = isEquiv (cong {x = refl {x = a}} {y = refl} (cong f))

  abstract
    all-one : (f : A → B) (a : A) (c : Connected A) (s : isGroupoid A)
      → One f a → (x y : A) → isEquiv (λ (p : x ≡ y) → S.∣ cong f p ∣₂)
    all-one f a c s e = move c a _ (λ x → isPropΠ λ y → isPropIsEquiv _)
      (move c a _ (λ y → isPropIsEquiv _) (image (cong f) e (s a a)))

    all-two : (f : A → B) (a : A) (c : Connected A) → Two f a → Second f
    all-two f a c e x p = shift x (move c a (Two f) (λ _ → isPropIsEquiv _) e x) p
      where
      shift : (x : A) → Two f x → (p : x ≡ x) → isEquiv (cong {x = p} {y = p} (cong f))
      shift x d p = subst (λ q → isEquiv (cong {x = q} {y = q} (cong f))) (sym (rUnit p))
        (rCancelIsEquiv (cong (cong f)) (cong {x = refl} {y = refl} (p ∙_))
          (subst (λ h → isEquiv (cong {x = refl} {y = refl} h))
            (sym (funExt (cong-∙ f p)))
            (snd (compEquiv (cong (cong f) , d)
              (cong (cong f p ∙_) , isEquiv→isEmbedding (snd (compPathlEquiv (cong f p))) _ _))))
          (isEquiv→isEmbedding (snd (compPathlEquiv p)) _ _))

module _ {A B C : Type} (f : A → B) (e : B ≃ C) where
  abstract
    after-one : (g : A → C) (h : (x : A) → g x ≡ fst e (f x)) →
      (a : A) → One g a → One f a
    after-one g h a d = cancel (cong (fst e)) (cong f)
      (subst (λ j → One j a) (funExt h) d) (isEquiv→isEmbedding (snd e) _ _)

    after-two : (g : A → C) (h : (x : A) → g x ≡ fst e (f x)) →
      (a : A) → Two g a → Two f a
    after-two g h a d = lCancelIsEquiv (cong (cong (fst e))) (cong (cong f))
      (subst (λ j → Two j a) (funExt h) d)
      (isEquiv→isEmbedding (isEquiv→isEmbedding (snd e) _ _) _ _)

module _ {A B C : Type} (e : A ≃ B) (g : B → C) where
  abstract
    before-two : (a : A) (b : B) → fst e a ≡ b → Two g b → Two (λ x → g (fst e x)) a
    before-two a b p d = snd (compEquiv
      (cong (cong (fst e)) , isEquiv→isEmbedding (isEquiv→isEmbedding (snd e) _ _) _ _)
      (cong (cong g) , subst (Two g) (sym p) d))

module Pull {X Y : Type} (x : X) (f : X → Y) where
  M : Pointed₀
  M = Y , f x
  N : Pointed₀
  N = X , x
  F = based x f

  L : (A Z : Pointed₀) → (const∙ A Z ≡ const∙ A Z) ≃ (A →∙ Ω Z)
  L A Z = isoToEquiv (ΩfunExtIso A Z)

  abstract
    one : (Z : Pointed₀) → Component (F (Ω Z)) → One (F Z) (const∙ _ _)
    one Z h = cancel (fst (L N Z)) (cong (F Z))
      (chain (F (Ω Z)) (fst (L M Z)) h (by-equiv _ (snd (L M Z)))) (snd (L N Z))

    two : (Z : Pointed₀) → isEquiv (F (Ω (Ω Z))) → Two (F Z) (const∙ _ _)
    two Z h = lCancelIsEquiv (cong (fst (L N Z))) (cong (cong (F Z)))
      (snd (compEquiv (cong (fst (L M Z)) , isEquiv→isEmbedding (snd (L M Z)) _ _)
                     (cong (F (Ω Z)) , first))) (isEquiv→isEmbedding (snd (L N Z)) _ _)
      where
      first : isEquiv (cong {x = const∙ _ _} {y = const∙ _ _} (F (Ω Z)))
      first = lCancelIsEquiv (fst (L N (Ω Z))) (cong (F (Ω Z)))
        (snd (compEquiv (L M (Ω Z)) (_ , h))) (snd (L N (Ω Z)))
