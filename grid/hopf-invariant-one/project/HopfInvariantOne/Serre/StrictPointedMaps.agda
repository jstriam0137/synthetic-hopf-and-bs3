{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.StrictPointedMaps where

-- Normalized composition with a strictly based map. The displayed
-- formulas retain the original basepoint path, and their comparison
-- with ordinary pointed composition includes the relevant unit path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; _⋀→refl_; _⋀∙→refl_)

precompose : {ℓA ℓB ℓC : Level} {A : Pointed ℓA} {B : Type ℓB} {C : Pointed ℓC}
  (f : typ A → B) → (B , f (pt A)) →∙ C → A →∙ C
precompose f g .fst x = g .fst (f x)
precompose f g .snd = g .snd

postcompose : {ℓA ℓB ℓC : Level} {A : Pointed ℓA} {B : Pointed ℓB} {C : Type ℓC}
  (f : A →∙ B) (g : typ B → C) → A →∙ (C , g (pt B))
postcompose f g .fst x = g (f .fst x)
postcompose f g .snd = cong g (f .snd)

precompose-comparison : {ℓA ℓB ℓC : Level} {A : Pointed ℓA} {B : Type ℓB} {C : Pointed ℓC}
  (f : typ A → B) (g : (B , f (pt A)) →∙ C)
  → g ∘∙ (f , refl) ≡ precompose f g
precompose-comparison f g = ΣPathP (refl , sym (lUnit (g .snd)))

postcompose-comparison : {ℓA ℓB ℓC : Level} {A : Pointed ℓA} {B : Pointed ℓB} {C : Type ℓC}
  (f : A →∙ B) (g : typ B → C)
  → (g , refl) ∘∙ f ≡ postcompose f g
postcompose-comparison f g = ΣPathP (refl , sym (rUnit (cong g (f .snd))))

smash-compose : {ℓ : Level} {A B : Pointed ℓ} {C D E F : Type ℓ}
  (f : typ A → C) (g : typ B → D) (h : C → E) (k : D → F)
  (x : A ⋀ B)
  → (h ⋀→refl k) ((f ⋀→refl g) x)
    ≡ ((λ a → h (f a)) ⋀→refl (λ b → k (g b))) x
smash-compose f g h k (inl x) = refl
smash-compose f g h k (inr x) = refl
smash-compose f g h k (push (inl x) i) = refl
smash-compose f g h k (push (inr x) i) = refl
smash-compose f g h k (push (push x j) i) = refl

smash-precompose : {ℓ ℓC : Level} {A B : Pointed ℓ} {C D E F : Type ℓ}
  (f : typ A → C) (g : typ B → D) (h : C → E) (k : D → F)
  {Z : Pointed ℓC}
  (μ : ((E , h (f (pt A))) ⋀∙ (F , k (g (pt B)))) →∙ Z)
  → precompose {A = A ⋀∙ B} (f ⋀→refl g)
      (precompose {A = (C , f (pt A)) ⋀∙ (D , g (pt B))} (h ⋀→refl k) μ)
    ≡ precompose {A = A ⋀∙ B} ((λ a → h (f a)) ⋀→refl (λ b → k (g b))) μ
smash-precompose f g h k μ = ΣPathP
  (funExt (λ x → cong (μ .fst) (smash-compose f g h k x)) , refl)
