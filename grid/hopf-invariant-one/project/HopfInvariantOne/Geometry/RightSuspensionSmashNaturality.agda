{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RightSuspensionSmashNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→∙)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
import HopfInvariantOne.Geometry.SuspensionSmashNaturality as Left
import HopfInvariantOne.Geometry.SmashCofiberRightConnecting as Right

private
  suspend-map : {A B : Pointed₀} → (A →∙ B) → Susp∙ (typ A) →∙ Susp∙ (typ B)
  suspend-map f = suspFun∙ (f .fst)
  susp-composite : {A B C : Pointed₀} (g : B →∙ C) (f : A →∙ B) → suspend-map (g ∘∙ f) ≡ suspend-map g ∘∙ suspend-map f
  susp-composite g f = ΣPathP (suspFunComp (g .fst) (f .fst) , rUnit refl)

module At {X X′ Y Y′ : Pointed₀} (f : X →∙ X′) (g : Y →∙ Y′) where
  private
    module U = Right.SuspensionSmashRight X Y using (forward; module L)
    module V = Right.SuspensionSmashRight X′ Y′ using (forward; module L)
    a : X ⋀∙ Y →∙ Y ⋀∙ X
    a = ⋀comm→∙
    b : X′ ⋀∙ Y′ →∙ Y′ ⋀∙ X′
    b = ⋀comm→∙
    c : Susp∙ (typ Y) ⋀∙ X →∙ X ⋀∙ Susp∙ (typ Y)
    c = ⋀comm→∙
    e : Susp∙ (typ Y′) ⋀∙ X′ →∙ X′ ⋀∙ Susp∙ (typ Y′)
    e = ⋀comm→∙
    inner : suspend-map (g ⋀→∙ f) ∘∙ suspend-map a ≡ suspend-map b ∘∙ suspend-map (f ⋀→∙ g)
    inner = sym (susp-composite (g ⋀→∙ f) a) ∙ cong suspend-map (sym (⋀comm-sq f g)) ∙ susp-composite b (f ⋀→∙ g)
    m = f ⋀→∙ suspend-map g
    t = suspend-map g ⋀→∙ f
    u = U.L.forward
    v = V.L.forward
    z = suspend-map (f ⋀→∙ g)
  abstract
    square : m ∘∙ U.forward ≡ V.forward ∘∙ z
    square = sym (∘∙-assoc m c (u ∘∙ suspend-map a))
      ∙ cong (_∘∙ (u ∘∙ suspend-map a)) (sym (⋀comm-sq (suspend-map g) f))
      ∙ ∘∙-assoc e t (u ∘∙ suspend-map a)
      ∙ cong (e ∘∙_) (sym (∘∙-assoc t u (suspend-map a)) ∙ cong (_∘∙ suspend-map a) (Left.Both.square g f)
        ∙ ∘∙-assoc v (suspend-map (g ⋀→∙ f)) (suspend-map a) ∙ cong (v ∘∙_) inner ∙ sym (∘∙-assoc v (suspend-map b) z))
      ∙ sym (∘∙-assoc e (v ∘∙ suspend-map b) z)
