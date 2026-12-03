{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StrictLongSmashSpan where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-idfun; ⋀→∙-comp)
open import HopfInvariantOne.Serre.PairingDeloopingSquare using (strict-smash-agrees)
import HopfInvariantOne.Serre.StrictSmashSquare as Strict

private
  flat : {T : Type₀} {z : T} {p q : z ≡ z} → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
  flat hp hq = cong₂ _∙_ hp hq ∙ sym (rUnit refl)

-- Strict source of the join uses the image basepoints; the ordinary
-- smashed arrows use the original basepoints and their supplied paths.
module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B) where
  module S = Strict.Construction {A = X} {B = Y} f g
  private
    a = f (pt X)
    b = g (pt Y)
  left : (u : B) → b ≡ u → X ⋀∙ (B , b) →∙ X ⋀∙ (B , u)
  left u t = idfun∙ X ⋀→∙ ((λ y → y) , t)
  right : (u : A) → a ≡ u → (A , a) ⋀∙ Y →∙ (A , u) ⋀∙ Y
  right u t = ((λ x → x) , t) ⋀→∙ idfun∙ Y
  private
    module Vertical (u : B) (t : b ≡ u) where
      v′ : (B , b) →∙ (B , u)
      v′ = (λ y → y) , t
      g′ : Y →∙ (B , b)
      g′ = g , refl
      p = cong (left u t ∘∙_) (sym (strict-smash-agrees {A = X} {B = Y} (λ x → x) g))
      q = sym (⋀→∙-comp (idfun∙ X) (idfun∙ X) g′ v′)
      factor : v′ ∘∙ g′ ≡ (g , t)
      factor = ΣPathP (refl , sym (lUnit t))
      r = cong₂ _⋀→∙_ (∘∙-idˡ (idfun∙ X)) factor
    module Horizontal (u : A) (t : a ≡ u) where
      u′ : (A , a) →∙ (A , u)
      u′ = (λ x → x) , t
      f′ : X →∙ (A , a)
      f′ = f , refl
      p = cong (right u t ∘∙_) (sym (strict-smash-agrees {A = X} {B = Y} f (λ y → y)))
      q = sym (⋀→∙-comp f′ u′ (idfun∙ Y) (idfun∙ Y))
      factor : u′ ∘∙ f′ ≡ (f , t)
      factor = ΣPathP (refl , sym (lUnit t))
      r = cong₂ _⋀→∙_ factor (∘∙-idˡ (idfun∙ Y))
  abstract
    left-arm : (u : B) (t : b ≡ u) → left u t ∘∙ S.vertical-before ≡ idfun∙ X ⋀→∙ (g , t)
    left-arm u t = V.p ∙ V.q ∙ V.r
      where module V = Vertical u t
    right-arm : (u : A) (t : a ≡ u) → right u t ∘∙ S.horizontal-before ≡ (f , t) ⋀→∙ idfun∙ Y
    right-arm u t = H.p ∙ H.q ∙ H.r
      where module H = Horizontal u t
    left-core : (u : B) (t : b ≡ u) (x : typ X) (y : typ Y)
      → cong (λ e → e .fst (inr (x , y))) (left-arm u t) ≡ refl
    left-core u t x y = cong-∙ ev V.p (V.q ∙ V.r) ∙ flat refl (cong-∙ ev V.q V.r ∙ flat refl refl)
      where
      module V = Vertical u t
      ev : (X ⋀∙ Y →∙ X ⋀∙ (B , u)) → typ (X ⋀∙ (B , u))
      ev e = e .fst (inr (x , y))
    right-core : (u : A) (t : a ≡ u) (x : typ X) (y : typ Y)
      → cong (λ e → e .fst (inr (x , y))) (right-arm u t) ≡ refl
    right-core u t x y = cong-∙ ev H.p (H.q ∙ H.r) ∙ flat refl (cong-∙ ev H.q H.r ∙ flat refl refl)
      where
      module H = Horizontal u t
      ev : (X ⋀∙ Y →∙ (A , u) ⋀∙ Y) → typ ((A , u) ⋀∙ Y)
      ev e = e .fst (inr (x , y))

module Chain {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Pointed₀}
  (f : X₁ →∙ X₀) (f' : X₂ →∙ X₁) (g : Y₁ →∙ Y₀) (g' : Y₂ →∙ Y₁) where
  ff = f ∘∙ f'
  gg = g ∘∙ g'
  module P = At X₂ Y₂ (ff .fst) (gg .fst)
  left = P.left (pt Y₀) (gg .snd)
  right = P.right (pt X₀) (ff .snd)
  module S = P.S
  h = (f ⋀→∙ idfun∙ Y₂) ∘∙ (f' ⋀→∙ idfun∙ Y₂)
  v = (idfun∙ X₂ ⋀→∙ g) ∘∙ (idfun∙ X₂ ⋀→∙ g')
  private
    module H where
      p = P.right-arm (pt X₀) (ff .snd)
      q = cong (ff ⋀→∙_) (sym (∘∙-idˡ (idfun∙ Y₂)))
      r = ⋀→∙-comp f' f (idfun∙ Y₂) (idfun∙ Y₂)
    module V where
      p = P.left-arm (pt Y₀) (gg .snd)
      q = cong (_⋀→∙ gg) (sym (∘∙-idˡ (idfun∙ X₂)))
      r = ⋀→∙-comp (idfun∙ X₂) (idfun∙ X₂) g' g
  abstract
    horizontal : right ∘∙ S.horizontal-before ≡ h
    horizontal = H.p ∙ H.q ∙ H.r
    vertical : left ∘∙ S.vertical-before ≡ v
    vertical = V.p ∙ V.q ∙ V.r
    horizontal-core : (x : typ X₂) (y : typ Y₂) → cong (λ e → e .fst (inr (x , y))) horizontal ≡ refl
    horizontal-core x y = cong-∙ ev H.p (H.q ∙ H.r) ∙ flat (P.right-core (pt X₀) (ff .snd) x y) (cong-∙ ev H.q H.r ∙ flat refl refl)
      where
      ev : (X₂ ⋀∙ Y₂ →∙ X₀ ⋀∙ Y₂) → typ (X₀ ⋀∙ Y₂)
      ev e = e .fst (inr (x , y))
    vertical-core : (x : typ X₂) (y : typ Y₂) → cong (λ e → e .fst (inr (x , y))) vertical ≡ refl
    vertical-core x y = cong-∙ ev V.p (V.q ∙ V.r) ∙ flat (P.left-core (pt Y₀) (gg .snd) x y) (cong-∙ ev V.q V.r ∙ flat refl refl)
      where
      ev : (X₂ ⋀∙ Y₂ →∙ X₂ ⋀∙ Y₀) → typ (X₂ ⋀∙ Y₀)
      ev e = e .fst (inr (x , y))
