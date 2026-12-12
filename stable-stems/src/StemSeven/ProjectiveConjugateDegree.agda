{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveConjugateDegree where

-- Conjugating all four circle coordinates acts on the attaching
-- sphere with sign +1. Pairwise inversion leaves the obstruction
-- on CP³ unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn using (S₊∙; ptSn; isConnectedPathSⁿ)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; L; power; attach; obs; module Sphere)
open import StemSeven.ProjectiveConjugate using (α; conjugate; D; projection; total; coord-natural)
open import StemSeven.JoinConjugate using (Scales; combine; turn)
import StemSeven.CircleConjugate as Circle

private
  loose : (v : L) → PT.∥ v ≡ refl ∥₁
  loose v = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
    (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3))) v refl))

  A : ℕ → Pointed₀
  A n = CP.coordinates n (pt BT) , CP.coordinate-point n

  scales : (n : ℕ) → Scales (A n) (D n) (suc n)
  scales zero = Circle.scale
  scales (suc n) = combine (A n) (Ω BT) (D n) α (suc n) (scales n) Circle.scale

  module On (n : ℕ) (f : CP.HP n → L) where
    chart = CP.total-coordinates n
    F : typ (A n) → L
    F = f ∘ CP.projection n ∘ invEq chart

    at : (u : CP.Total n) → F (fst chart u) ≡ f (CP.projection n u)
    at u = cong (f ∘ CP.projection n) (retEq chart u)

    over : F (pt (A n)) ≡ refl → (u : CP.Total n) →
      f (conjugate n (CP.projection n u)) ≡ turn (suc n) (f (CP.projection n u))
    over c u = cong f (sym (projection n u)) ∙ sym (at (total n u))
      ∙ cong F (coord-natural n u) ∙ scales n F c (fst chart u)
      ∙ cong (turn (suc n)) (at u)

abstract
  degree : (f : CP.HP 3 → L) → obs 3 (f ∘ conjugate 3) ≡ obs 3 f
  degree f = PT.rec (ST.squash₂ _ _) (λ c →
    cong (Sphere.value 6) (funExt λ x → U.over c
      (invEq (StemSeven.ProjectiveExtension.total 3) x)))
    (loose (U.F (pt (A 3))))
    where
    module U = On 3 f
