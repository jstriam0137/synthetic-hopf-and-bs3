{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RelativeClassFamily where

-- A family with a chosen integral lift of Sq² Sq¹ m extends
-- over the modified third stage once the remaining rows vanish.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)
open import AdamsTerms using (H; module At)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates; module On; K; P; module I; add)
open ST using (∣_∣₂)

private
  abstract
    cancel : {U : Pointed₀} (d : ℕ) {X : Pointed₀} (f g : X →∙ K d) (j : U →∙ X) (x : fst (H U d)) →
      ∣ f ∘∙ j ∣₂ ≡ x → ∣ g ∘∙ j ∣₂ ≡ x → ∣ add d f g ∘∙ j ∣₂ ≡ 0ₕ∙ d
    cancel {U} d f g j x t u = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d) refl)
      ∙ cong₂ (AbGroupStr._+_ (snd (H U d))) t u ∙ At.red-two U d x

module Along (U : Pointed₀) (m : fst (H U 60)) (gap₄ : SqRed⁺ 60 4 m ≡ 0ₕ∙ 64)
   (X : Pointed₀) (o : Observations X (coordinates P3)) (v : U →∙ X) where
  private module C = On false X o
  a = SqRed⁺ 61 2 (SqRed⁺ 60 1 m)
  Integral = Σ[ r ∈ (U →∙ I.Z) ] ∣ I.s ∘∙ r ∣₂ ≡ a
  module Z = I.Product X
  Proof : Type
  Proof = Σ[ g ∈ (U →∙ C.next) ] (C.p ∘∙ (C.projection ∘∙ g)) ≡ v

  private
    pair : (g : U →∙ I.Z) → U →∙ C.B
    pair g = (λ x → fst v x , fst g x) , λ i → snd v i , snd g i

    left : (g : U →∙ I.Z) → C.p ∘∙ pair g ≡ v
    left g = ΣPathP (refl , sym (rUnit (snd v)))

  module Given
    (r₀ : ∣ o (0 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 46)
    (r₁ : ∣ o (1 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 49)
    (r₂ : ∣ o (2 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 53)
    (r₃ : ∣ o (3 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 54)
    (r₄ : ∣ o (4 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 55)
    (r₅ : ∣ o (5 , tt) ∘∙ v ∣₂ ≡ m)
    (r₆ : ∣ o (6 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 61)
    (r₇ : ∣ o (7 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 63)
    (r₈ : ∣ o (8 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 64) where
    module With (z : Integral) where
      b = pair (fst z)
      module R = Coordinates {L = coordinates P} C.adjusted b
        using (CoordinateZero; merely-lift)

      private
        abstract
          reads : (d : ℕ) (u : X →∙ K d) → ∣ (u ∘∙ C.p) ∘∙ b ∣₂ ≡ ∣ u ∘∙ v ∣₂
          reads d u = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d) refl)

          third : ∣ (C.third ∘∙ C.p) ∘∙ b ∣₂ ≡ a
          third = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
            ∙ cong (λ z → SqRed⁺ 61 2 (SqRed⁺ 60 1 z)) r₅

          integral : ∣ (I.s ∘∙ C.q) ∘∙ b ∣₂ ≡ a
          integral = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl) ∙ snd z

          last : ∣ ((Sq⁺∙ 60 4 ∘∙ C.m) ∘∙ C.p) ∘∙ b ∣₂ ≡ 0ₕ∙ 64
          last = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)
            ∙ cong (SqRed⁺ 60 4) r₅ ∙ gap₄

          all : R.CoordinateZero
          all (0 , _) = reads 46 (o (0 , tt)) ∙ r₀
          all (1 , _) = reads 49 (o (1 , tt)) ∙ r₁
          all (2 , _) = reads 53 (o (2 , tt)) ∙ r₂
          all (3 , _) = reads 54 (o (3 , tt)) ∙ r₃
          all (4 , _) = reads 55 (o (4 , tt)) ∙ r₄
          all (5 , _) = cancel 63 (C.third ∘∙ C.p) (I.s ∘∙ C.q) b a third integral
          all (6 , _) = reads 61 C.sixth ∙ r₆
          all (7 , _) = reads 63 (o (7 , tt)) ∙ r₇
          all (8 , _) = reads 64 (o (8 , tt)) ∙ r₈
          all (9 , _) = last

      abstract
        exists : T.∥ Proof ∥₁
        exists = T.map (λ { (g , p) → g , cong (C.p ∘∙_) p ∙ left (fst z) }) (R.merely-lift all)
