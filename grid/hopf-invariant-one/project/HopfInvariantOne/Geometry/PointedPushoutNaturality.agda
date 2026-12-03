{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.PointedPushoutNaturality where

-- Actual postcomposition and both full pointed computation laws for
-- pushout recursion. The proof retains the supplied glue path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.PointedPushout as P

private variable ℓ : Level

module Construction {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) where
  module U = P.Universal f g

  post : {Z W : Pointed ℓ} → (Z →∙ W) → P.Cocone f g Z → P.Cocone f g W
  post k (u , v , h) = (k ∘∙ u) , (k ∘∙ v) ,
    ((∘∙-assoc k u f ∙ cong (k ∘∙_) h) ∙ sym (∘∙-assoc k v g))

  rawPost : {Z W : Pointed ℓ} → (Z →∙ W) → P.RawCocone f g Z → P.RawCocone f g W
  rawPost k (u , v , h , upt) = (k .fst ∘ u) , (k .fst ∘ v) ,
    (λ a → cong (k .fst) (h a)) , (cong (k .fst) upt ∙ k .snd)

  post-glue-point : {Z W : Pointed ℓ} (k : Z →∙ W) (c : P.Cocone f g Z) (a : typ A)
    → (λ i → post k c .snd .snd i .fst a) ≡ cong (k .fst) (λ i → c .snd .snd i .fst a)
  post-glue-point k (u , v , h) a =
    cong-∙ (λ q → q .fst a) (∘∙-assoc k u f ∙ cong (k ∘∙_) h) (sym (∘∙-assoc k v g))
    ∙ cong (_∙ refl) (cong-∙ (λ q → q .fst a) (∘∙-assoc k u f) (cong (k ∘∙_) h))
    ∙ sym (rUnit (refl ∙ cong (k .fst) (λ i → h i .fst a)))
    ∙ sym (lUnit (cong (k .fst) (λ i → h i .fst a)))

  post-raw : {Z W : Pointed ℓ} (k : Z →∙ W) (c : P.Cocone f g Z)
    → P.forget-cocone f g W (post k c) ≡ rawPost k (P.forget-cocone f g Z c)
  post-raw k c = ΣPathP (refl , ΣPathP (refl , ΣPathP (funExt (post-glue-point k c) , refl)))

  raw-map-post : {Z W : Pointed ℓ} (k : Z →∙ W) (c : P.RawCocone f g Z)
    → P.raw-to-map f g W (rawPost k c) ≡ k ∘∙ P.raw-to-map f g Z c
  raw-map-post k c = ΣPathP
    ((funExt λ { (inl b) → refl ; (inr c) → refl ; (push a i) → refl }) , refl)

  rec-post : {Z W : Pointed ℓ} (k : Z →∙ W) (c : P.Cocone f g Z)
    → U.rec W (post k c) ≡ k ∘∙ U.rec Z c
  rec-post {Z = Z} {W = W} k c = cong (P.raw-to-map f g W) (post-raw k c)
    ∙ raw-map-post k (P.forget-cocone f g Z c)

  rec-injective : (Z : Pointed ℓ) {c d : P.Cocone f g Z}
    → U.rec Z c ≡ U.rec Z d → c ≡ d
  rec-injective Z {c} {d} equal = sym (Iso.ret (P.mappingIso f g Z) c)
    ∙ cong (Iso.inv (P.mappingIso f g Z)) equal ∙ Iso.ret (P.mappingIso f g Z) d

  restrict : (Z : Pointed ℓ) → (U.P →∙ Z) → P.Cocone f g Z
  restrict Z F = post F U.cocone

  rec-universal : U.rec U.P U.cocone ≡ idfun∙ U.P
  rec-universal = Iso.sec (P.mappingIso f g U.P) (idfun∙ U.P)

  restrict-rec : (Z : Pointed ℓ) (c : P.Cocone f g Z) → restrict Z (U.rec Z c) ≡ c
  restrict-rec Z c = rec-injective Z
    (rec-post (U.rec Z c) U.cocone
     ∙ cong (U.rec Z c ∘∙_) rec-universal ∙ ∘∙-idˡ (U.rec Z c))

  rec-restrict : (Z : Pointed ℓ) (F : U.P →∙ Z) → U.rec Z (restrict Z F) ≡ F
  rec-restrict Z F = rec-post F U.cocone ∙ cong (F ∘∙_) rec-universal ∙ ∘∙-idˡ F

  restrictionIso : (Z : Pointed ℓ) → Iso (U.P →∙ Z) (P.Cocone f g Z)
  restrictionIso Z = iso (restrict Z) (U.rec Z) (restrict-rec Z) (rec-restrict Z)

  rec-left : (Z : Pointed ℓ) (c : P.Cocone f g Z) → U.rec Z c ∘∙ U.left ≡ c .fst
  rec-left Z c = cong fst (restrict-rec Z c)

  rec-right : (Z : Pointed ℓ) (c : P.Cocone f g Z) → U.rec Z c ∘∙ U.right ≡ c .snd .fst
  rec-right Z c = cong (λ q → q .snd .fst) (restrict-rec Z c)
