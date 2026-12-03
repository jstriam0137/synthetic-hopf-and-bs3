{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StrictLongSmashAttachmentArms where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-idfun; ⋀→∙-comp)
open import HopfInvariantOne.Serre.PairingDeloopingSquare using (strict-smash-agrees)
import HopfInvariantOne.Geometry.StrictLongSmashSpan as Span

module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B) where
  module P = Span.At X Y f g
  private
    a = f (pt X)
    b = g (pt Y)
  bottom : (u : A) (p : a ≡ u) (v : B) (q : b ≡ v) → (A , a) ⋀∙ (B , b) →∙ (A , u) ⋀∙ (B , v)
  bottom u p v q = ((λ x → x) , p) ⋀→∙ ((λ y → y) , q)
  L R : (u : A) (p : a ≡ u) (v : B) (q : b ≡ v) → Type₀
  L u p v q = bottom u p v q ∘∙ P.S.horizontal-after ≡ ((f , p) ⋀→∙ idfun∙ (B , v)) ∘∙ P.left v q
  R u p v q = bottom u p v q ∘∙ P.S.vertical-after ≡ (idfun∙ (A , u) ⋀→∙ (g , q)) ∘∙ P.right u p
  private
    h : X ⋀∙ (B , b) →∙ (A , a) ⋀∙ (B , b)
    h = _⋀→∙_ {A = X} {B = (B , b)} (f , refl) (idfun∙ (B , b))
    z : (A , a) ⋀∙ Y →∙ (A , a) ⋀∙ (B , b)
    z = _⋀→∙_ {A = (A , a)} {B = Y} (idfun∙ (A , a)) (g , refl)
    at-left : L a refl b refl
    at-left = cong (_∘∙ P.S.horizontal-after) (⋀→∙-idfun {A = (A , a)} {B = (B , b)}) ∙ ∘∙-idʳ P.S.horizontal-after
      ∙ sym (strict-smash-agrees {A = X} {B = (B , b)} f (λ y → y)) ∙ sym (∘∙-idˡ h)
      ∙ cong (h ∘∙_) (sym (⋀→∙-idfun {A = X} {B = (B , b)}))
    at-right : R a refl b refl
    at-right = cong (_∘∙ P.S.vertical-after) (⋀→∙-idfun {A = (A , a)} {B = (B , b)}) ∙ ∘∙-idʳ P.S.vertical-after
      ∙ sym (strict-smash-agrees {A = (A , a)} {B = Y} (λ x → x) g) ∙ sym (∘∙-idˡ z)
      ∙ cong (z ∘∙_) (sym (⋀→∙-idfun {A = (A , a)} {B = Y}))
  abstract
    left : ∀ u p v q → L u p v q
    left u p v q = J (λ u p → ∀ v q → L u p v q) (λ v q → J (L a refl) at-left q) p v q
    right : ∀ u p v q → R u p v q
    right u p v q = J (λ u p → ∀ v q → R u p v q) (λ v q → J (R a refl) at-right q) p v q

module Chain {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Pointed₀} (f : X₁ →∙ X₀) (u : X₂ →∙ X₁) (g : Y₁ →∙ Y₀) (v : Y₂ →∙ Y₁) where
  module E = Span.Chain f u g v
  module P = At X₂ Y₂ (E.ff .fst) (E.gg .fst)
  bottom = P.bottom (pt X₀) (E.ff .snd) (pt Y₀) (E.gg .snd)
  h = (f ⋀→∙ idfun∙ Y₀) ∘∙ (u ⋀→∙ idfun∙ Y₀)
  z = (idfun∙ X₀ ⋀→∙ g) ∘∙ (idfun∙ X₀ ⋀→∙ v)
  abstract
    left : bottom ∘∙ E.S.horizontal-after ≡ h ∘∙ E.left
    left = P.left (pt X₀) (E.ff .snd) (pt Y₀) (E.gg .snd)
      ∙ cong (_∘∙ E.left) (cong (E.ff ⋀→∙_) (sym (∘∙-idˡ (idfun∙ Y₀))) ∙ ⋀→∙-comp u f (idfun∙ Y₀) (idfun∙ Y₀))
    right : bottom ∘∙ E.S.vertical-after ≡ z ∘∙ E.right
    right = P.right (pt X₀) (E.ff .snd) (pt Y₀) (E.gg .snd)
      ∙ cong (_∘∙ E.right) (cong (_⋀→∙ E.gg) (sym (∘∙-idˡ (idfun∙ X₀))) ∙ ⋀→∙-comp (idfun∙ X₀) (idfun∙ X₀) v g)
