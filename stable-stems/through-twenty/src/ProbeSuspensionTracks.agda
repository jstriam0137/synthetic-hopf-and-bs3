{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeSuspensionTracks where

-- Instability fixes the tracks, before forming the test fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-cup-suspend)
open import SuspendedProjectiveClass using (K; suspend-null; unstable)
import SuspendedUniversalClass

module At (B : Pointed₀) (n : ℕ) (u : B →∙ K n) where
  module L = SuspendedUniversalClass.From B
  w : (k : ℕ) → L.U k →∙ K (k + n)
  w zero = u
  w (suc k) = cup-suspend (k + n) (w k)

  abstract
    agrees : (k : ℕ) → ∣ w k ∣₂ ≡ fst (L.rise k n) ∣ u ∣₂
    agrees zero = refl
    agrees (suc k) = cup-suspension-standard (k + n) ∣ w k ∣₂
      ∙ cong (fst (L.S.up k n {A = L.U k})) (agrees k)

    value : (k : ℕ) → ∣ w k ∣₂ ≡ fst (L.up k n) ∣ u ∣₂
    value k = agrees k ∙ L.agrees k n ∣ u ∣₂

    first : (k : ℕ) → n + 1 < 10 →
      Sq⁺∙ (k + n + 1) 10 ∘∙ (Sq⁺∙ (k + n) 1 ∘∙ w k) ≡ const∙ _ _
    first zero h = unstable (n + 1) 10 h _
    first (suc k) h =
      cong (Sq⁺∙ (suc (k + n + 1)) 10 ∘∙_) (Sq⁺-cup-suspend (k + n) 1 (w k))
      ∙ Sq⁺-cup-suspend (k + n + 1) 10 (Sq⁺∙ (k + n) 1 ∘∙ w k)
      ∙ suspend-null (k + n + 1 + 10) (first k h)

    second : (k : ℕ) → n + 1 + 2 < 8 →
      Sq⁺∙ (k + n + 1 + 2) 8 ∘∙ (Sq⁺∙ (k + n + 1) 2 ∘∙ (Sq⁺∙ (k + n) 1 ∘∙ w k))
        ≡ const∙ _ _
    second zero h = unstable (n + 1 + 2) 8 h _
    second (suc k) h =
      cong (Sq⁺∙ (suc (k + n + 1 + 2)) 8 ∘∙_)
        (cong (Sq⁺∙ (suc (k + n + 1)) 2 ∘∙_) (Sq⁺-cup-suspend (k + n) 1 (w k))
         ∙ Sq⁺-cup-suspend (k + n + 1) 2 (Sq⁺∙ (k + n) 1 ∘∙ w k))
      ∙ Sq⁺-cup-suspend (k + n + 1 + 2) 8
          (Sq⁺∙ (k + n + 1) 2 ∘∙ (Sq⁺∙ (k + n) 1 ∘∙ w k))
      ∙ suspend-null (k + n + 1 + 2 + 8) (second k h)
