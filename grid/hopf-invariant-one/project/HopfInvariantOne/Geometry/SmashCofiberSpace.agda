{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberSpace where

-- The space-level smash/cofiber equivalence, proved by actual pushout
-- pasting and the pinned 3x3 isomorphism. No naturality-free inference
-- from a family of mapping-type isomorphisms is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (3x3-span; pushoutIso; pushoutIdfunEquiv)
open import Cubical.HITs.Wedge.Base using (_⋁_; proj⋁ᵣ; ⋁↪)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; _⋀→∙_; ⋀-fun≡)
import HopfInvariantOne.Geometry.WedgeCofiber as Wedge
import HopfInvariantOne.Geometry.ProductPushout as Product

module Strict {ℓ : Level} (A B : Pointed ℓ) {T : Type ℓ} (f : typ A → T) where
  Target : Pointed ℓ
  Target = T , f (pt A)

  module W = Wedge.Construction A B f
  module R = Product.Cofiber f (typ B)

  smash-map : A ⋀∙ B →∙ Target ⋀∙ B
  smash-map = (f , refl) ⋀→∙ idfun∙ B

  private
    open 3x3-span

    diagram : 3x3-span
    diagram .A00 = Unit
    diagram .A02 = typ B
    diagram .A04 = typ B
    diagram .A20 = Unit
    diagram .A22 = A ⋁ B
    diagram .A24 = typ A × typ B
    diagram .A40 = Unit
    diagram .A42 = Target ⋁ B
    diagram .A44 = T × typ B
    diagram .f10 = idfun Unit
    diagram .f12 = proj⋁ᵣ
    diagram .f14 = snd
    diagram .f30 = idfun Unit
    diagram .f32 = W.map
    diagram .f34 = R.map
    diagram .f01 _ = tt
    diagram .f21 _ = tt
    diagram .f41 _ = tt
    diagram .f03 = idfun (typ B)
    diagram .f23 = ⋁↪
    diagram .f43 = ⋁↪
    diagram .H11 _ = refl
    diagram .H13 (inl a) = refl
    diagram .H13 (inr b) = refl
    diagram .H13 (push tt i) = refl
    diagram .H31 _ = refl
    diagram .H33 (inl a) = refl
    diagram .H33 (inr b) = refl
    diagram .H33 (push tt i) = refl

    topEquiv : A0□ diagram ≃ Unit
    topEquiv = invEquiv (pushoutIdfunEquiv (λ (_ : typ B) → tt))

    row-right : f3□ diagram ≡ smash-map .fst
    row-right = funExt (⋀-fun≡ {A = A} {B = B} (f3□ diagram) (smash-map .fst) refl
      (λ _ → refl)
      (λ a i j → (push (inl (f a)) ∙ refl) i)
      (λ b i j → (push (inr b) ∙ refl) i))

    rowsIso : Iso (A○□ diagram) (cofib (smash-map .fst))
    rowsIso = pushoutIso (f1□ diagram) (f3□ diagram) (λ _ → tt) (smash-map .fst)
      (idEquiv _) topEquiv (idEquiv _)
      (funExt λ x → isPropUnit _ _) row-right

    left-contractible : isContr (A□0 diagram)
    left-contractible .fst = inl tt
    left-contractible .snd (inl tt) = refl
    left-contractible .snd (inr tt) = push tt
    left-contractible .snd (push tt i) j = push tt (i ∧ j)

    product-wedge : (w : cofib∙ f ⋁ B)
      → Iso.fun R.productIso (f□3 diagram (W.backward w)) ≡ ⋁↪ w
    product-wedge (inl (inl tt)) = refl
    product-wedge (inl (inr a)) = refl
    product-wedge (inl (push a i)) j =
      (cong-∙∙ (Iso.fun R.productIso) refl (push (a , pt B)) refl
       ∙ cong (λ p → refl ∙∙ p ∙∙ refl) (R.forward-push a (pt B))
       ∙ sym (rUnit (λ i → push a i , pt B))) j i
    product-wedge (inr b) = refl
    product-wedge (push tt i) = refl

    columns-left : (λ (_ : cofib∙ f ⋁ B) → inl tt) ≡ f□1 diagram ∘ W.backward
    columns-left = funExt λ w → left-contractible .snd (f□1 diagram (W.backward w))

    columns-right : Iso.inv R.productIso ∘ (⋁↪ {A = cofib∙ f} {B = B})
      ≡ f□3 diagram ∘ W.backward
    columns-right = funExt λ w →
      sym (cong (Iso.inv R.productIso) (product-wedge w))
      ∙ Iso.ret R.productIso (f□3 diagram (W.backward w))

    smashToColumns : Iso (cofib∙ f ⋀ B) (A□○ diagram)
    smashToColumns = pushoutIso (λ _ → tt) ⋁↪ (f□1 diagram) (f□3 diagram)
      (isoToEquiv (invIso W.normalizedIso))
      (pushoutIdfunEquiv (idfun Unit))
      (isoToEquiv (invIso R.productIso)) columns-left columns-right

    column-right : A□4 diagram → A□○ diagram
    column-right = inr

  cofiberSmashIso : Iso (cofib (smash-map .fst)) (cofib∙ f ⋀ B)
  cofiberSmashIso = compIso (invIso rowsIso)
    (compIso (invIso (3x3-Iso diagram)) (invIso smashToColumns))

  forward-base : Iso.fun cofiberSmashIso (inl tt) ≡ inl tt
  forward-base =
    cong (Iso.inv smashToColumns ∘ Iso.inv (3x3-Iso diagram))
      (Iso.ret rowsIso (inl (inl tt)))
    ∙ Iso.ret smashToColumns (inl tt)

  forward-product : (a : T) (b : typ B)
    → Iso.fun cofiberSmashIso (inr (inr (a , b))) ≡ inr (inr a , b)
  forward-product a b =
    cong (Iso.inv smashToColumns ∘ Iso.inv (3x3-Iso diagram))
      (Iso.ret rowsIso (inr (inr (a , b))))
    ∙ cong (Iso.inv smashToColumns)
      (cong column-right (sym (Iso.ret R.productIso (inr (a , b)))))
    ∙ Iso.ret smashToColumns (inr (inr a , b))

  cofiberSmashEquiv : cofib∙ (smash-map .fst) ≃∙ (cofib∙ f ⋀∙ B)
  cofiberSmashEquiv = isoToEquiv cofiberSmashIso , forward-base

cofiberSmashEquiv : {ℓ : Level} {A A' : Pointed ℓ} (f : A →∙ A') (B : Pointed ℓ)
  → cofib∙ ((f ⋀→∙ idfun∙ B) .fst) ≃∙ (cofib∙ (f .fst) ⋀∙ B)
cofiberSmashEquiv {A = A} {A' = A'} f B = →∙J
  (λ a' f → cofib∙ ((f ⋀→∙ idfun∙ B) .fst) ≃∙ (cofib∙ (f .fst) ⋀∙ B))
  (λ f → Strict.cofiberSmashEquiv A B f) f
