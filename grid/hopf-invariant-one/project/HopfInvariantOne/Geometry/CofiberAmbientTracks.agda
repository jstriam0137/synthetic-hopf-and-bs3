{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.CofiberAmbientTracks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Mapping

module At {ℓ : Level} {A B : Pointed ℓ} (f : A →∙ B) (T : Type ℓ) where
  X = cofib∙ (f .fst)
  module AtPoint (z : T) where
    Z : Pointed ℓ
    Z = T , z
    raw = Cof.cofiberMappingIso (f .fst) Z
    pointed = Cone.pointedConeRawIso f Z
    e = Cone.pointedConeMappingIso f Z

    section-at : (u : X →∙ Z) (b : typ B) → cong (λ w → w .fst (inr b)) (Iso.sec e u) ≡ refl
    section-at u b = cong-∙ (λ w → w .fst (inr b)) (cong (Iso.fun raw) (Iso.sec pointed (Iso.inv raw u))) (Iso.sec raw u)
      ∙ cong₂ _∙_ refl (Mapping.cofiber-section-at (f .fst) Z u b) ∙ sym (rUnit refl)

    retraction-at : (u : Cone.PointedCone f Z) (b : typ B) → cong (λ w → w .fst .fst b) (Iso.ret e u) ≡ refl
    retraction-at u b = cong-∙ (λ w → w .fst .fst b)
      (cong (Iso.inv pointed) (Iso.ret raw (Iso.fun pointed u))) (Iso.ret pointed u) ∙ sym (rUnit refl)
