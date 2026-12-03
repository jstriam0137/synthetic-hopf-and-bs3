{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.MixedFiberCores where

-- A genuine map A smash fib(g) to fib(id_A smash g), and its version
-- in the other argument. Both formulas retain the input null path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_)
import Cubical.HITs.Pushout.Base as PO
import HopfInvariantOne.Serre.SmashAxisNull as Axis
open import HopfInvariantOne.Serre.SmashCornerNulls using (strict-compose)
open import HopfInvariantOne.Serre.SmashCornerNullValues using (apply-three)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift

module Vertical {ℓ : Level} (A Y : Pointed ℓ) {B : Type ℓ} (g : typ Y → B) where
  B∙ : Pointed ℓ
  B∙ = B , g (pt Y)
  G = fiber∙ {A = Y} {B = B∙} (g , refl)
  v : A ⋀∙ Y →∙ A ⋀∙ B∙
  v = _⋀∙→refl_ {A = A} {B = Y} (λ a → a) g
  base : A ⋀∙ G →∙ A ⋀∙ Y
  base = _⋀∙→refl_ {A = A} {B = G} (λ a → a) fst
  module Zero = Axis.Right {A = A} {B = G} (λ a → a) B∙ using (null)
  reduction = strict-compose {A = A} {B = G} (λ a → a) fst (λ a → a) g
  move : v ∘∙ base ≡ const∙ (A ⋀∙ G) (A ⋀∙ B∙)
  move = reduction ∙ (λ i → _⋀∙→refl_ {A = A} {B = G} (λ a → a) (λ y → y .snd i)) ∙ Zero.null
  core : A ⋀∙ G →∙ fiber∙ v
  core = Lift.PointedLift.pointed-lift v base move
  trace : (a : typ A) (y : typ G) → core .fst (PO.inr (a , y)) .snd
    ≡ (cong (λ b → PO.inr (a , b)) (y .snd) ∙ sym (PO.push (PO.inl a)))
  trace a y = apply-three (λ h → h .fst (PO.inr (a , y))) reduction
    (λ i → _⋀∙→refl_ {A = A} {B = G} (λ a → a) (λ y → y .snd i)) Zero.null
    ∙ sym (lUnit _)

module Horizontal {ℓ : Level} (X B : Pointed ℓ) {A : Type ℓ} (f : typ X → A) where
  A∙ : Pointed ℓ
  A∙ = A , f (pt X)
  F = fiber∙ {A = X} {B = A∙} (f , refl)
  h : X ⋀∙ B →∙ A∙ ⋀∙ B
  h = _⋀∙→refl_ {A = X} {B = B} f (λ b → b)
  base : F ⋀∙ B →∙ X ⋀∙ B
  base = _⋀∙→refl_ {A = F} {B = B} fst (λ b → b)
  module Zero = Axis.Left A∙ {A = F} {B = B} (λ b → b) using (null)
  reduction = strict-compose {A = F} {B = B} fst (λ b → b) f (λ b → b)
  move : h ∘∙ base ≡ const∙ (F ⋀∙ B) (A∙ ⋀∙ B)
  move = reduction ∙ (λ i → _⋀∙→refl_ {A = F} {B = B} (λ x → x .snd i) (λ b → b)) ∙ Zero.null
  core : F ⋀∙ B →∙ fiber∙ h
  core = Lift.PointedLift.pointed-lift h base move
  trace : (x : typ F) (b : typ B) → core .fst (PO.inr (x , b)) .snd
    ≡ (cong (λ a → PO.inr (a , b)) (x .snd) ∙ sym (PO.push (PO.inr b)))
  trace x b = apply-three (λ h → h .fst (PO.inr (x , b))) reduction
    (λ i → _⋀∙→refl_ {A = F} {B = B} (λ x → x .snd i) (λ b → b)) Zero.null
    ∙ sym (lUnit _)
