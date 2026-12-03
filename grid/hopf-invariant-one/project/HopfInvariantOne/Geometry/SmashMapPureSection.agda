{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashMapPureSection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.SmashMapping as Smash

module At {ℓ : Level} (A B : Pointed ℓ) (T : Type ℓ) where
  X = A ⋀∙ B

  map-sec : {z : T} (F : X →∙ (T , z)) (a : typ A) (b : typ B)
    → cong (λ w → w .fst (inr (a , b))) (Smash.map-sec A B (T , z) F) ≡ refl
  map-sec = →∙J (λ z F → (a : typ A) (b : typ B) →
    cong (λ w → w .fst (inr (a , b))) (Smash.map-sec A B (T , z) F) ≡ refl)
    (λ F a b → cong (cong (λ w → w .fst (inr (a , b))))
      (JRefl (λ z p → Smash.to-map A B (T , z) (Smash.to-data A B (T , z) (F , p)) ≡ (F , p)) _))

