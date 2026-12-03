{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SuspensionSmashNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (Unit*∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.SmashCofiberConnecting as Actual
import HopfInvariantOne.Geometry.SmashCofiberFactorNaturality as Factor
import HopfInvariantOne.Geometry.SmashCofiberArrowNaturality as Arrow
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.SmashZero as Zero
import HopfInvariantOne.Geometry.CofiberCounit as Cof

private
  cancel : {A B Z : Pointed₀} (e : A ≃∙ B) (f g : B →∙ Z)
    → f ∘∙ ≃∙map e ≡ g ∘∙ ≃∙map e → f ≡ g
  cancel e f g h = sym (∘∙-idˡ f) ∙ cong (f ∘∙_) (sym (≃∙→ret/sec∙ e .snd))
    ∙ sym (∘∙-assoc f (≃∙map e) inv) ∙ cong (_∘∙ inv) h
    ∙ ∘∙-assoc g (≃∙map e) inv ∙ cong (g ∘∙_) (≃∙→ret/sec∙ e .snd) ∙ ∘∙-idˡ g
    where inv = ≃∙map (invEquiv∙ e)

  paste : {A S C M A′ S′ C′ M′ : Pointed₀} (d : A ≃∙ S) (d′ : A′ →∙ S′)
    (l : A →∙ C) (l′ : A′ →∙ C′) (e : C →∙ M) (e′ : C′ →∙ M′) (F : S →∙ M) (F′ : S′ →∙ M′)
    (a : A →∙ A′) (s : S →∙ S′) (c : C →∙ C′) (m : M →∙ M′)
    → F ∘∙ ≃∙map d ≡ e ∘∙ l → F′ ∘∙ d′ ≡ e′ ∘∙ l′ → m ∘∙ e ≡ e′ ∘∙ c
    → c ∘∙ l ≡ l′ ∘∙ a → d′ ∘∙ a ≡ s ∘∙ ≃∙map d → m ∘∙ F ≡ F′ ∘∙ s
  paste d d′ l l′ e e′ F F′ a s c m bottom top ms cs ds = cancel d (m ∘∙ F) (F′ ∘∙ s)
    (∘∙-assoc m F (≃∙map d) ∙ cong (m ∘∙_) bottom ∙ sym (∘∙-assoc m e l)
      ∙ cong (_∘∙ l) ms ∙ ∘∙-assoc e′ c l ∙ cong (e′ ∘∙_) cs ∙ sym (∘∙-assoc e′ l′ a)
      ∙ cong (_∘∙ a) (sym top) ∙ ∘∙-assoc F′ d′ a ∙ cong (F′ ∘∙_) ds ∙ sym (∘∙-assoc F′ s (≃∙map d)))

module Right (X : Pointed₀) {Y Y′ : Pointed₀} (g : Y →∙ Y′) where
  private
    module S = Actual.SuspensionSmash X Y using (module D; module L; module E; forward; computes)
    module T = Actual.SuspensionSmash X Y′ using (module D; module L; module E; forward; computes)
    module N = Factor.Construction {A = X} {A' = Unit*∙} {B = Y} {B' = Y′} (Zero.to-unit X) g using (source-arrow; target-arrow; on-domain; on-codomain; module Cofiber; cofiber-map; smash-map; forward-square)
    δ = Cof.connecting∙ (Zero.to-unit X .fst)
  abstract
    square : (idfun∙ (Susp∙ (typ X)) ⋀→∙ g) ∘∙ S.forward ≡ T.forward ∘∙ suspFun∙ ((idfun∙ X ⋀→∙ g) .fst)
    square = paste S.D.equivalence (≃∙map T.D.equivalence) S.L.forward T.L.forward S.E.forward T.E.forward S.forward T.forward
      N.cofiber-map (suspFun∙ (N.on-domain .fst)) N.smash-map (idfun∙ (Susp∙ (typ X)) ⋀→∙ g)
      S.computes T.computes (sym (Grid.smash-square δ g)) N.forward-square
      (Cof.connecting-natural∙ (N.source-arrow .fst) (N.target-arrow .fst) (N.on-domain .fst) (N.on-codomain .fst) N.Cofiber.square-at)

module Left {X X′ : Pointed₀} (f : X →∙ X′) (Y : Pointed₀) where
  private
    module S = Actual.SuspensionSmash X Y using (module D; module L; module E; forward; computes)
    module T = Actual.SuspensionSmash X′ Y using (module D; module L; module E; forward; computes)
    unit : Unit*∙ {ℓ-zero} →∙ Unit*∙ {ℓ-zero}
    unit = idfun∙ _
    tx : X →∙ Unit*∙ {ℓ-zero}
    tx = Zero.to-unit X
    ty : X′ →∙ Unit*∙ {ℓ-zero}
    ty = Zero.to-unit X′
    terminal : unit ∘∙ tx ≡ ty ∘∙ f
    terminal = ∘∙-idʳ {A = X} {B = Unit*∙} tx ∙ sym (Zero.constant-compose {A = X} {B = X′} {C = Unit*∙} f)
    module N = Arrow.Construction {A = X} {B = Unit*∙} {A' = X′} {B' = Unit*∙} tx ty f unit terminal Y using (module Plain; module Smashed; forward-square)
    δ = Cof.connecting∙ (tx .fst)
    δ′ = Cof.connecting∙ (ty .fst)
    sx = suspFun∙ (f .fst)
    iy = idfun∙ Y
    natural = Cof.connecting-natural∙ (tx .fst) (ty .fst) (f .fst) (unit .fst) N.Plain.square-at
    caps : (sx ⋀→∙ iy) ∘∙ S.E.forward ≡ T.E.forward ∘∙ (N.Plain.map ⋀→∙ iy)
    caps = sym (⋀→∙-comp δ sx iy iy) ∙ cong (_⋀→∙ (iy ∘∙ iy)) (sym natural) ∙ ⋀→∙-comp N.Plain.map δ′ iy iy
  abstract
    square : (sx ⋀→∙ iy) ∘∙ S.forward ≡ T.forward ∘∙ suspFun∙ ((f ⋀→∙ iy) .fst)
    square = paste S.D.equivalence (≃∙map T.D.equivalence) S.L.forward T.L.forward S.E.forward T.E.forward S.forward T.forward
      N.Smashed.map (suspFun∙ ((f ⋀→∙ iy) .fst)) (N.Plain.map ⋀→∙ iy) (sx ⋀→∙ iy) S.computes T.computes caps N.forward-square
      (Cof.connecting-natural∙ ((tx ⋀→∙ iy) .fst) ((ty ⋀→∙ iy) .fst) ((f ⋀→∙ iy) .fst) ((unit ⋀→∙ iy) .fst) N.Smashed.square-at)

private
  factors : {A A′ B B′ : Pointed₀} (f : A →∙ A′) (g : B →∙ B′)
    → (idfun∙ A′ ⋀→∙ g) ∘∙ (f ⋀→∙ idfun∙ B) ≡ f ⋀→∙ g
  factors {A′ = A′} {B = B} f g = sym (⋀→∙-comp f (idfun∙ A′) (idfun∙ B) g)
    ∙ cong₂ _⋀→∙_ (∘∙-idʳ f) (∘∙-idˡ g)
  susp-comp : {A B C : Pointed₀} (g : B →∙ C) (f : A →∙ B) →
    suspFun∙ ((g ∘∙ f) .fst) ≡ suspFun∙ (g .fst) ∘∙ suspFun∙ (f .fst)
  susp-comp g f = ΣPathP (suspFunComp (g .fst) (f .fst) , rUnit refl)

module Both {X X′ Y Y′ : Pointed₀} (f : X →∙ X′) (g : Y →∙ Y′) where
  private
    module U = Actual.SuspensionSmash X Y using (forward)
    module V = Actual.SuspensionSmash X′ Y using (forward)
    module W = Actual.SuspensionSmash X′ Y′ using (forward)
    sx = suspFun∙ (f .fst)
    a = f ⋀→∙ idfun∙ Y
    b = idfun∙ X′ ⋀→∙ g
    a′ = sx ⋀→∙ idfun∙ Y
    b′ = idfun∙ (Susp∙ (typ X′)) ⋀→∙ g
    sa = suspFun∙ (a .fst)
    sb = suspFun∙ (b .fst)
  abstract
    square : (sx ⋀→∙ g) ∘∙ U.forward ≡ W.forward ∘∙ suspFun∙ ((f ⋀→∙ g) .fst)
    square = cong (_∘∙ U.forward) (sym (factors sx g)) ∙ ∘∙-assoc b′ a′ U.forward
      ∙ cong (b′ ∘∙_) (Left.square f Y) ∙ sym (∘∙-assoc b′ V.forward sa)
      ∙ cong (_∘∙ sa) (Right.square X′ g) ∙ ∘∙-assoc W.forward sb sa
      ∙ cong (W.forward ∘∙_) (sym (susp-comp b a) ∙ cong (λ z → suspFun∙ (z .fst)) (factors f g))
