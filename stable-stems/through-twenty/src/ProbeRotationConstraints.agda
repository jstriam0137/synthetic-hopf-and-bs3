{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationConstraints where

-- Read the constraints on the middle variables of a rotation.
-- All three equations come from one comparison in the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙; coHomHom∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import ProbeRotationColumns using (M; entry; value)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

module At {U W Y : Pointed₀} (p : W →∙ U) (b : M →∙ Y) (g : U →∙ Y)
  (z₁ : Y →∙ K 53) (z₂ : Y →∙ K 55) (z₃ : Y →∙ K 60)
  (c₁ : ∣ z₁ ∘∙ b ∣₂ ≡ SqRed⁺ 52 1 ∣ entry 2 ∣₂)
  (c₂ : ∣ z₂ ∘∙ b ∣₂ ≡ SqRed⁺ 53 2 ∣ entry 3 ∣₂)
  (c₃ : ∣ z₃ ∘∙ b ∣₂ ≡ value)
  (e₁ : ∣ z₁ ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
  (e₂ : ∣ z₂ ∘∙ g ∣₂ ≡ 0ₕ∙ 55)
  (e₃ : ∣ z₃ ∘∙ g ∣₂ ≡ 0ₕ∙ 60) where

  module On (u : W →∙ M)
    (a₁ : z₁ ∘∙ (g ∘∙ p) ≡ z₁ ∘∙ (b ∘∙ u))
    (a₂ : z₂ ∘∙ (g ∘∙ p) ≡ z₂ ∘∙ (b ∘∙ u))
    (a₃ : z₃ ∘∙ (g ∘∙ p) ≡ z₃ ∘∙ (b ∘∙ u)) where
    private
      abstract
        restrict : (n : ℕ) (z : Y →∙ K n) (x : fst (H M n)) → ∣ z ∘∙ b ∣₂ ≡ x →
          ∣ z ∘∙ g ∣₂ ≡ 0ₕ∙ n → z ∘∙ (g ∘∙ p) ≡ z ∘∙ (b ∘∙ u) → coHomFun∙ n u x ≡ 0ₕ∙ n
        restrict n z x c e a = cong (coHomFun∙ n u) (sym c)
          ∙ cong ∣_∣₂ (∘∙-assoc z b u ∙ sym a ∙ sym (∘∙-assoc z g p))
          ∙ cong (coHomFun∙ n p) e ∙ pres1 (snd (coHomHom∙ n p))

    abstract
      first : SqRed⁺ 52 1 (coHomFun∙ 52 u ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53
      first = sym (SqRed⁺-natural 52 1 u ∣ entry 2 ∣₂) ∙ restrict 53 z₁ _ c₁ e₁ a₁

      second : SqRed⁺ 53 2 (coHomFun∙ 53 u ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55
      second = sym (SqRed⁺-natural 53 2 u ∣ entry 3 ∣₂) ∙ restrict 55 z₂ _ c₂ e₂ a₂

      third : coHomFun∙ 60 u value ≡ 0ₕ∙ 60
      third = restrict 60 z₃ value c₃ e₃ a₃
