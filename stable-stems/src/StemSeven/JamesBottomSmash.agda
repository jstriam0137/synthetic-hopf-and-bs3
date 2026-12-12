{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBottomSmash where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪; proj⋁ᵣ)
open import Cubical.HITs.SmashProduct using (_⋀_)
import Cubical.HITs.Pushout as P
open import StemSeven.JamesBottomCancel using (module Cancel; inc)

private
  term : {A : Type₀} → A → Unit
  term _ = tt

module Axes (X Y : Pointed₀) where
  bottom : typ X → typ X × typ Y
  bottom x = x , pt Y
  vertical : typ Y → P.cofib bottom
  vertical y = P.inr (pt X , y)
  Double = P.cofib vertical

  private
    axes = ⋁↪ {A = X} {B = Y}
    project : X ⋁ Y → Unit × typ Y
    project w = tt , proj⋁ᵣ {A = X} {B = Y} w
    N = P.Pushout project axes
    q : Unit × typ Y → N
    q = P.inl
    eq₁ = Cancel.from-horizontal X Y axes
    cylinder : (y : typ Y) → fst eq₁ (vertical y) ≡ q (tt , y)
    cylinder y = sym (P.push (P.inr y))
    Y' : typ Y ≃ (Unit × typ Y)
    Y' = isoToEquiv (iso (tt ,_) snd (λ _ → refl) (λ _ → refl))
    replace : Double ≃ P.cofib q
    replace = P.pushoutEquiv term vertical term q Y' (idEquiv Unit) eq₁ refl (funExt cylinder)
    paste = isoToEquiv (P.PushoutDistr.PushoutDistrIso term project axes)

  double≃smash : Double ≃ (X ⋀ Y)
  double≃smash = compEquiv replace paste

  outer-point : fst double≃smash (P.inl tt) ≡ P.inl tt
  outer-point = refl

  inner→outer : Path Double (P.inr (P.inl tt)) (P.inl tt)
  inner→outer = cong (inc vertical) (P.push (pt X)) ∙ sym (P.push (pt Y))
