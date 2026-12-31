{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SmashNorm where

-- Relate the norm for the interchange of smash factors to its action
-- on maps out of the smash product.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Equiv using (isEquiv; idIsEquiv)
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using
  (_⋀_; _⋀∙_; _⋀→refl_; ⋀comm→; ⋀comm→²)
open import NormNaturality using (Involution; action; Intertwines)

module At (X Y : Pointed₀) where
  P = X ⋀ X
  P∙ = X ⋀∙ X
  M = P∙ →∙ Y

  exchange : P → P
  exchange = ⋀comm→ {A = X} {B = X}

  twice : (x : P) → exchange (exchange x) ≡ x
  twice = ⋀comm→² {A = X} {B = X}

  reverse : M → M
  reverse (g , p) = (λ x → g (exchange x)) , p

  reflect : (g : M) → reverse (reverse g) ≡ g
  reflect (g , p) i = (λ x → g (twice x i)) , p

  orbit : Involution M
  orbit = action reverse reflect

module Pre {A B : Type₀} (f : A → B) (x : A) (Y : Pointed₀) where
  restrict : (B , f x) →∙ Y → (A , x) →∙ Y
  restrict (g , p) = (λ a → g (f a)) , p

  abstract
    good : isEquiv f → isEquiv restrict
    good h = EquivJ (λ Z e → (z : Z) →
        isEquiv {A = (B , fst e z) →∙ Y} {B = (Z , z) →∙ Y}
          (λ g → (λ a → fst g (fst e a)) , snd g))
      (λ _ → idIsEquiv _) (f , h) x

module Pair (X : Pointed₀) {B : Type₀} (f : typ X → B) (Y : Pointed₀) where
  module A = At X Y
  module C = At (B , f (pt X)) Y

  square : A.P → C.P
  square = _⋀→refl_ {A = X} {B = X} f f

  pre : C.M → A.M
  pre = Pre.restrict square (inl tt) Y

  private
    e : (x : A.P) → square (A.exchange x) ≡ C.exchange (square x)
    e (inl tt) = refl
    e (inr p) = refl
    e (push (inl a) i) = refl
    e (push (inr b) i) = refl
    e (push (push tt k) i) = refl

    c : (x : A.P) → Square (e (A.exchange x)) (sym (C.twice (square x)))
      (cong square (A.twice x)) (cong C.exchange (e x))
    c (inl tt) = refl
    c (inr p) = refl
    c (push (inl a) i) = refl
    c (push (inr b) i) = refl
    c (push (push tt k) i) = refl

  compatible : Intertwines C.orbit A.orbit pre
  Intertwines.e compatible (g , p) i = (λ a → g (e a i)) , p
  Intertwines.c compatible (g , p) i j = (λ a → g (c a i j)) , p
