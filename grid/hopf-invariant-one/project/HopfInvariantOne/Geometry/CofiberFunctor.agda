{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberFunctor where

-- Identity, composition, and homotopy invariance for the actual cofiber
-- maps with their specified square homotopies.  The proofs include push
-- paths, so these laws can be used in coherent arrow comparisons.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import HopfInvariantOne.Geometry.CofiberCounit
  using (cofiber-extension; cofiber-extension∙; cofiber-map; cofiber-map∙;
         extension-after-cofiber-map; extension-after-cofiber-map∙)

private
  variable
    ℓ : Level
    A B A' B' A'' B'' : Type ℓ

cofiber-map-id : (f : A → B)
  → cofiber-map f f (idfun _) (idfun _) (λ _ → refl) ≡ idfun (cofib f)
cofiber-map-id f = funExt λ
  { (inl tt) → refl
  ; (inr b) → refl
  ; (push a i) → λ j → rUnit (push a) (~ j) i }

cofiber-map-id∙ : (f : A → B)
  → cofiber-map∙ f f (idfun _) (idfun _) (λ _ → refl) ≡ idfun∙ (cofib∙ f)
cofiber-map-id∙ f = ΣPathP (cofiber-map-id f , refl)

module Composition (f : A → B) (g : A' → B') (h : A'' → B'')
  (a : A → A') (b : B → B') (square : (x : A) → b (f x) ≡ g (a x))
  (c : A' → A'') (d : B' → B'') (square' : (x : A') → d (g x) ≡ h (c x)) where

  composite-square : (x : A) → (d ∘ b) (f x) ≡ h ((c ∘ a) x)
  composite-square x = cong d (square x) ∙ square' (a x)

  private
    inclusion : B'' → cofib h
    inclusion = inr

    cone-path : (x : A'') → Path (cofib h) (inl tt) (inr (h x))
    cone-path = push

    composite-glue : (x : A)
      → (cone-path (c (a x)) ∙ cong inclusion (sym (square' (a x))))
          ∙ cong (inclusion ∘ d) (sym (square x))
        ≡ cone-path (c (a x)) ∙ cong inclusion (sym (composite-square x))
    composite-glue x =
      sym (assoc (cone-path (c (a x)))
        (cong inclusion (sym (square' (a x)))) (cong (inclusion ∘ d) (sym (square x))))
      ∙ cong (cone-path (c (a x)) ∙_)
          (sym (cong-∙ inclusion (sym (square' (a x))) (sym (cong d (square x))))
            ∙ cong (cong inclusion) (sym (symDistr (cong d (square x)) (square' (a x)))))

  cofiber-map-compose :
    cofiber-map g h c d square' ∘ cofiber-map f g a b square
      ≡ cofiber-map f h (c ∘ a) (d ∘ b) composite-square
  cofiber-map-compose =
    extension-after-cofiber-map f g a b square (inl tt) (inr ∘ d)
      (λ x → push (c x) ∙ cong inr (sym (square' x)))
    ∙ cong (cofiber-extension f (inl tt) (inr ∘ (d ∘ b))) (funExt composite-glue)

  cofiber-map-compose∙ :
    cofiber-map∙ g h c d square' ∘∙ cofiber-map∙ f g a b square
      ≡ cofiber-map∙ f h (c ∘ a) (d ∘ b) composite-square
  cofiber-map-compose∙ =
    extension-after-cofiber-map∙ f g a b square (inl tt) (inr ∘ d)
      (λ x → push (c x) ∙ cong inr (sym (square' x)))
    ∙ cong (cofiber-extension∙ f (inl tt) (inr ∘ (d ∘ b))) (funExt composite-glue)

module ArrowHomotopy (f g : A → B) (p : (x : A) → f x ≡ g x) where

  forward : cofib f → cofib g
  forward = cofiber-map f g (idfun _) (idfun _) p

  backward : cofib g → cofib f
  backward = cofiber-map g f (idfun _) (idfun _) (λ x → sym (p x))

  backward-forward : backward ∘ forward ≡ idfun (cofib f)
  backward-forward = Composition.cofiber-map-compose f g f
    (idfun _) (idfun _) p (idfun _) (idfun _) (λ x → sym (p x))
    ∙ cong (cofiber-map f f (idfun _) (idfun _)) (funExt λ x → rCancel (p x))
    ∙ cofiber-map-id f

  forward-backward : forward ∘ backward ≡ idfun (cofib g)
  forward-backward = Composition.cofiber-map-compose g f g
    (idfun _) (idfun _) (λ x → sym (p x)) (idfun _) (idfun _) p
    ∙ cong (cofiber-map g g (idfun _) (idfun _)) (funExt λ x → lCancel (p x))
    ∙ cofiber-map-id g

  cofiber-iso : Iso (cofib f) (cofib g)
  Iso.fun cofiber-iso = forward
  Iso.inv cofiber-iso = backward
  Iso.sec cofiber-iso = funExt⁻ forward-backward
  Iso.ret cofiber-iso = funExt⁻ backward-forward

  cofiber-equivalence∙ : cofib∙ f ≃∙ cofib∙ g
  cofiber-equivalence∙ = isoToEquiv cofiber-iso , refl
