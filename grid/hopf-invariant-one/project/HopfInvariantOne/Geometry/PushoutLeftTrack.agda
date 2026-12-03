{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PushoutLeftTrack where

-- Normalize the *existing* left-arm homotopy, including all counit,
-- injectivity and cocone round-trip terms. No change of square is made.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (inl)
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Nat

private
  two : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} (h : X → Y) {a b c : X}
    (p : a ≡ b) (q : b ≡ c) {z : Y}
    (u : h a ≡ z) (v : h b ≡ z) (w : h c ≡ z)
    → PathP (λ i → u i ≡ v i) (cong h p) refl
    → PathP (λ i → v i ≡ w i) (cong h q) refl
    → PathP (λ i → u i ≡ w i) (cong h (p ∙ q)) refl
  two h p q u v w ep eq =
    (cong-∙ h p q) ◁ (λ i → ep i ∙ eq i) ▷ sym (rUnit refl)

module Span {ℓ} {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) where
  module U = P.Universal f g
  module N = Nat.Construction f g
  module At (x : typ B) where
    e : {Z : Pointed ℓ} → P.Cocone f g Z → typ Z
    e c = c .fst .fst x
    ev : {Z : Pointed ℓ} → U.P →∙ Z → typ Z
    ev k = k .fst (inl x)

    ret-zero : (Z : Pointed ℓ) (c : P.Cocone f g Z) → cong e (Iso.ret (P.mappingIso f g Z) c) ≡ refl
    ret-zero Z c = two e _ (P.cocone-ret f g Z c) refl refl refl refl refl

    sec-zero : cong ev N.rec-universal ≡ refl
    sec-zero = two ev _ (Iso.sec (P.rawMappingIso f g U.P) (idfun∙ U.P)) refl refl refl refl refl

    module Rec (Z : Pointed ℓ) (c : P.Cocone f g Z) where
      F = U.rec Z c
      post-zero : cong ev (N.rec-post F U.cocone) ≡ refl
      post-zero = two (ev {Z}) (cong (P.raw-to-map f g Z) (N.post-raw F U.cocone)) (N.raw-map-post F (P.forget-cocone f g U.P U.cocone))
        refl refl refl refl refl
      mid = N.rec-post F U.cocone ∙ cong (F ∘∙_) N.rec-universal ∙ ∘∙-idˡ F
      mid-zero : cong ev mid ≡ refl
      mid-zero = two (ev {Z}) (N.rec-post F U.cocone) (cong (F ∘∙_) N.rec-universal ∙ ∘∙-idˡ F) refl refl refl post-zero
        (two (ev {Z}) (cong (F ∘∙_) N.rec-universal) (∘∙-idˡ F) refl refl refl
          (cong (cong (F .fst)) sec-zero) refl)

      original-track : (λ i → N.rec-left Z c i .fst x) ≡ refl
      original-track = two (e {Z}) (sym (Iso.ret (P.mappingIso f g Z) (N.restrict Z F)))
        (cong (Iso.inv (P.mappingIso f g Z)) mid ∙ Iso.ret (P.mappingIso f g Z) c) refl refl refl
        (cong sym (ret-zero Z (N.restrict Z F)))
        (two (e {Z}) (cong (Iso.inv (P.mappingIso f g Z)) mid) (Iso.ret (P.mappingIso f g Z) c) refl refl refl mid-zero (ret-zero Z c))
