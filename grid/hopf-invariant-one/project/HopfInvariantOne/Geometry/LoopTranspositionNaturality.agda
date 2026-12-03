{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopTranspositionNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.CoherentCofiberCounit using (congruence-loop)

swap : (X : Pointed₀) → Ω (Ω X) →∙ Ω (Ω X)
swap X = flipSquare , refl

module Strict (X : Pointed₀) (Y : Type₀) (f : typ X → Y) where
  private
    B : Pointed₀
    B = Y , f (pt X)
    c : X →∙ B
    c = f , refl
    l : Ω X →∙ Ω B
    l = cong f , refl
    k = Ω→ (Ω→ c)
    raw : Ω (Ω X) →∙ Ω (Ω B)
    raw = cong (l .fst) , refl
    computes : k ≡ raw
    computes = cong Ω→ (congruence-loop f (pt X)) ∙ congruence-loop (l .fst) refl
  natural : k ∘∙ swap X ≡ swap B ∘∙ k
  natural = cong (_∘∙ swap X) computes ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) refl
    ∙ cong (swap B ∘∙_) (sym computes)

natural : {X Y : Pointed₀} (f : X →∙ Y) → Ω→ (Ω→ f) ∘∙ swap X ≡ swap Y ∘∙ Ω→ (Ω→ f)
natural {X} {Y} = →∙J (λ y f → Ω→ (Ω→ f) ∘∙ swap X ≡ swap (typ Y , y) ∘∙ Ω→ (Ω→ f)) (Strict.natural X (typ Y))
