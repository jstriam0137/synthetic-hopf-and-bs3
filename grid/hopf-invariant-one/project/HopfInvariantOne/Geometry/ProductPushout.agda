{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ProductPushout where

-- Actual product/pushout and product/cofiber isomorphisms. The forward
-- and inverse maps are given on all point and path constructors.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; cofib; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)

module Construction {ℓA ℓB ℓC ℓT : Level}
  {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (f : A → B) (g : A → C) (T : Type ℓT) where

  left : A × T → B × T
  left (a , t) = f a , t

  right : A × T → C × T
  right (a , t) = g a , t

  forward : Pushout left right → Pushout f g × T
  forward (inl (b , t)) = inl b , t
  forward (inr (c , t)) = inr c , t
  forward (push (a , t) i) = push a i , t

  backward : Pushout f g × T → Pushout left right
  backward (inl b , t) = inl (b , t)
  backward (inr c , t) = inr (c , t)
  backward (push a i , t) = push (a , t) i

  productIso : Iso (Pushout left right) (Pushout f g × T)
  productIso .Iso.fun = forward
  productIso .Iso.inv = backward
  productIso .Iso.sec (inl b , t) = refl
  productIso .Iso.sec (inr c , t) = refl
  productIso .Iso.sec (push a i , t) = refl
  productIso .Iso.ret (inl (b , t)) = refl
  productIso .Iso.ret (inr (c , t)) = refl
  productIso .Iso.ret (push (a , t) i) = refl

module Cofiber {ℓA ℓB ℓT : Level} {A : Type ℓA} {B : Type ℓB}
  (f : A → B) (T : Type ℓT) where

  map : A × T → B × T
  map (a , t) = f a , t

  private
    unitProductIso : Iso T (Unit × T)
    unitProductIso .Iso.fun t = tt , t
    unitProductIso .Iso.inv = snd
    unitProductIso .Iso.sec (tt , t) = refl
    unitProductIso .Iso.ret t = refl

    comparison : Iso (Pushout snd map)
      (Pushout (λ (pair : A × T) → tt , pair .snd) map)
    comparison = pushoutIso snd map (λ pair → tt , pair .snd) map
      (idEquiv _) (isoToEquiv unitProductIso) (idEquiv _) refl refl

  productIso : Iso (Pushout snd map) (cofib f × T)
  productIso = compIso comparison (Construction.productIso (λ (_ : A) → tt) f T)

  forward-left : (t : T) → Iso.fun productIso (inl t) ≡ (inl tt , t)
  forward-left t = refl

  forward-right : (b : B) (t : T) → Iso.fun productIso (inr (b , t)) ≡ (inr b , t)
  forward-right b t = refl

  forward-push : (a : A) (t : T)
    → cong (Iso.fun productIso) (push (a , t)) ≡ (λ i → push a i , t)
  forward-push a t =
    cong-∙∙ (Construction.forward (λ (_ : A) → tt) f T) refl (push (a , t)) refl
    ∙ sym (rUnit (λ i → push a i , t))
