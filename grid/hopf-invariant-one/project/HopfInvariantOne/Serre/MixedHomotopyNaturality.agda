{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.MixedHomotopyNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; _⋀∙→refl_)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-identity-point)
open import HopfInvariantOne.Serre.PairingDeloopingSquare using (strict-smash-agrees)
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Smash

module Construction {ℓ : Level} (A B Z : Pointed ℓ) (p q : ℕ)
  (x : πAb p A .fst) (y : πAb q B .fst) where
  module U = Smash.Universal A B p q
  t = U.universal x y
  abstract
    left : {C : Type ℓ} (f : typ A → C)
      (u : A ⋀∙ B →∙ Z) (v : (C , f (pt A)) ⋀∙ B →∙ Z)
      → u ≡ v ∘∙ (_⋀∙→refl_ {A = A} {B = B} f (λ b → b))
      → πAbMap U.degree u .fst t
        ≡ Smash.Smash.pairing p q v (πAbMap p (f , refl) .fst x) y
    left f u v square = Smash.natural (f , refl) (idfun∙ B) u (idfun∙ (A ⋀∙ B)) v
      (∘∙-idˡ u ∙ square ∙ cong (v ∘∙_) (sym (strict-smash-agrees {A = A} {B = B} f (λ b → b))))
      p q x y ∙ cong (Smash.Smash.pairing p q v (πAbMap p (f , refl) .fst x))
        (map-identity-point q B y)

    right : {D : Type ℓ} (g : typ B → D)
      (u : A ⋀∙ B →∙ Z) (v : A ⋀∙ (D , g (pt B)) →∙ Z)
      → u ≡ v ∘∙ (_⋀∙→refl_ {A = A} {B = B} (λ a → a) g)
      → πAbMap U.degree u .fst t
        ≡ Smash.Smash.pairing p q v x (πAbMap q (g , refl) .fst y)
    right g u v square = Smash.natural (idfun∙ A) (g , refl) u (idfun∙ (A ⋀∙ B)) v
      (∘∙-idˡ u ∙ square ∙ cong (v ∘∙_) (sym (strict-smash-agrees {A = A} {B = B} (λ a → a) g)))
      p q x y ∙ cong (λ a → Smash.Smash.pairing p q v a (πAbMap q (g , refl) .fst y))
        (map-identity-point p A x)
