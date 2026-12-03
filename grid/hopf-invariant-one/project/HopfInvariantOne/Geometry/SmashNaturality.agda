{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.SmashNaturality where

-- Target naturality for the explicit smash adjunction. All equalities
-- include the based path and the overlap square of the pinned smash.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀-fun≡)
import HopfInvariantOne.Geometry.SmashMapping as S

private variable ℓ : Level

postcompose-strict : {A B C : Pointed ℓ} {T : Type ℓ}
  (v : typ C → T) (u : A →∙ (B →∙ C ∙))
  → (v , refl) ∘∙ S.uncurry u ≡ S.uncurry (post∘∙ B (v , refl) ∘∙ u)
postcompose-strict {A = A} {B = B} {C = C} v u = ΣPathP
  ((funExt (⋀-fun≡ _ _ refl (λ _ → refl)
    (λ a → flipSquare (cong sym (rUnit (cong v (u .fst a .snd)))))
    (λ b → flipSquare (cong sym (sym (r-image b)))))) , sym (rUnit refl))
  where
  r-image : (b : typ B)
    → (λ i → (post∘∙ B (v , refl) ∘∙ u) .snd i .fst b)
      ≡ cong v (λ i → u .snd i .fst b)
  r-image b = cong-∙ (λ q → q .fst b)
    (cong (post∘∙ B (v , refl) .fst) (u .snd)) (post∘∙ B (v , refl) .snd)
    ∙ sym (rUnit (cong v (λ i → u .snd i .fst b)))

uncurry-postcompose : {A B C D : Pointed ℓ}
  (v : C →∙ D) (u : A →∙ (B →∙ C ∙))
  → v ∘∙ S.uncurry u ≡ S.uncurry (post∘∙ B v ∘∙ u)
uncurry-postcompose {A = A} {B = B} {C = C} {D = D} = →∙J
  (λ d v → (u : A →∙ (B →∙ C ∙))
    → v ∘∙ S.uncurry u ≡ S.uncurry (post∘∙ B v ∘∙ u))
  (λ v u → postcompose-strict {A = A} {B = B} {C = C} v u)
