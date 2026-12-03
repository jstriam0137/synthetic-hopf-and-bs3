{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashMappingPureNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Pushout.Base using (cofib∙; inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashNaturality as SmashNatural
import HopfInvariantOne.Geometry.SmashFactorNaturality as Factor
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Map
import HopfInvariantOne.Geometry.SmashCofiberFactorNaturality as Vary
import HopfInvariantOne.Geometry.SmashAdjunctionPureTracks as Tracks
import HopfInvariantOne.Geometry.CofiberAmbientTracks as Ambient

private variable ℓ : Level

zero-loop : {T : Type ℓ} {x : T} {p q : x ≡ x} → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
zero-loop hp hq = cong₂ _∙_ hp hq ∙ sym (rUnit refl)

curry-post : {A B Z W : Pointed ℓ} (v : Z →∙ W) (u : A ⋀∙ B →∙ Z) (a : typ A) (b : typ B)
  → cong (λ w → w .fst a .fst b) (Map.curry-postcompose v u) ≡ refl
curry-post {A = A} {B} {Z} {W} v u a b = cong-∙ ev (cong (Iso.inv target) (p ∙ q)) r
  ∙ zero-loop (cong-∙ point p q ∙ zero-loop
    (cong (cong (v .fst)) (cong sym (Tracks.At.AtPoint.section-at A B (typ Z) (pt Z) u a b)))
    (Map.uncurry-postcompose-core v (Iso.inv source u) a b))
    (Tracks.At.AtPoint.retraction-at A B (typ W) (pt W) post a b)
  where
  source = Smash.adjunctionIso A B Z
  target = Smash.adjunctionIso A B W
  ev : (A →∙ (B →∙ W ∙)) → typ W
  ev w = w .fst a .fst b
  point : (A ⋀∙ B →∙ W) → typ W
  point w = w .fst (inr (a , b))
  post = post∘∙ B v ∘∙ Iso.inv source u
  p = cong (v ∘∙_) (sym (Iso.sec source u))
  q = SmashNatural.uncurry-postcompose v (Iso.inv source u)
  r = Iso.ret target post

curry-factor : {A B B′ Z : Pointed ℓ} (v : B →∙ B′) (u : A ⋀∙ B′ →∙ Z) (a : typ A) (b : typ B)
  → cong (λ w → w .fst a .fst b) (Vary.curry-factor v u) ≡ refl
curry-factor {A = A} {B} {B′} {Z} v u a b = cong-∙ ev (cong (Iso.inv target) (p ∙ q)) r
  ∙ zero-loop (cong-∙ point p q ∙ zero-loop
    (cong sym (Tracks.At.AtPoint.section-at A B′ (typ Z) (pt Z) u a (v .fst b)))
    (Factor.uncurry-factor-core v (Iso.inv source u) a b))
    (Tracks.At.AtPoint.retraction-at A B (typ Z) (pt Z) post a b)
  where
  source = Smash.adjunctionIso A B′ Z
  target = Smash.adjunctionIso A B Z
  ev : (A →∙ (B →∙ Z ∙)) → typ Z
  ev w = w .fst a .fst b
  point : (A ⋀∙ B →∙ Z) → typ Z
  point w = w .fst (inr (a , b))
  post = Factor.precompose-map v Z ∘∙ Iso.inv source u
  p = cong (_∘∙ (idfun∙ A ⋀→∙ v)) (sym (Iso.sec source u))
  q = Factor.uncurry-factor v (Iso.inv source u)
  r = Iso.ret target post

cone-extract : {A A′ Z W : Pointed ℓ} (f : A →∙ A′) (v : Z →∙ W) (u : cofib∙ (f .fst) →∙ Z) (a : typ A′)
  → cong (λ w → w .fst .fst a) (Map.cone-extraction-postcompose f v u) ≡ refl
cone-extract {Z = Z} {W = W} f v u a = cong-∙ ev (cong (Iso.inv target) (p ∙ q)) r
  ∙ zero-loop (cong-∙ point p q ∙ zero-loop
    (cong (cong (v .fst)) (cong sym (Ambient.At.AtPoint.section-at f (typ Z) (pt Z) u a)))
    (Map.cone-extension-natural-at f v (Iso.inv source u) a))
    (Ambient.At.AtPoint.retraction-at f (typ W) (pt W) post a)
  where
  source = Cone.pointedConeMappingIso f Z
  target = Cone.pointedConeMappingIso f W
  ev : Cone.PointedCone f W → typ W
  ev w = w .fst .fst a
  point : (cofib∙ (f .fst) →∙ W) → typ W
  point w = w .fst (inr a)
  post = Cone.pointed-cone-postcompose f v (Iso.inv source u)
  p = cong (v ∘∙_) (sym (Iso.sec source u))
  q = Cone.pointed-cone-extension-natural f v (Iso.inv source u)
  r = Iso.ret target post
