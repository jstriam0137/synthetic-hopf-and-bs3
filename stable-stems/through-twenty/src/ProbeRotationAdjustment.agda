{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationAdjustment where

-- Three independently adjustable columns. Each adjustment preserves
-- the equations in degrees 53, 55 and 60. The two tests of the last
-- column have to agree, since its direction changes both at once.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
open import ProbeRotationColumns using (M; entry; expression; value)
open import ProbeCharacter using (χ)
import ProbeRotationCriterion
import BinaryCohomologyCorrection

module Over (W : Pointed₀) (ψ : χ W)
    (kills : (x : fst (H W 52)) (y : fst (H W 53)) →
      fst ψ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
        (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x)) ≡ false) where

  t₂ : AbGroupHom (H W 52) Scalars
  t₂ = compGroupHom (SqRed⁺Hom 52 2) (compGroupHom (SqRed⁺Hom 54 5) ψ)
  t₃ : AbGroupHom (H W 53) Scalars
  t₃ = compGroupHom (SqRed⁺Hom 53 6) ψ
  t₄ t₄₁ : AbGroupHom (H W 54) Scalars
  t₄ = compGroupHom (SqRed⁺Hom 54 5) ψ
  t₄₁ = compGroupHom (SqRed⁺Hom 54 1) (compGroupHom (SqRed⁺Hom 55 4) ψ)

  module With (a : W →∙ K 52) (b : W →∙ K 53) (c : W →∙ K 54)
    (low₂ : SqRed⁺ 52 1 ∣ a ∣₂ ≡ 0ₕ∙ 53)
    (low₃ : SqRed⁺ 53 2 ∣ b ∣₂ ≡ 0ₕ∙ 55)
    (first₃ : SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 ∣ b ∣₂)) ≡ 0ₕ∙ 60)
    (second₃ : SqRed⁺ 53 7 ∣ b ∣₂ ≡ 0ₕ∙ 60)
    (zero₄ : SqRed⁺ 55 5 (SqRed⁺ 54 1 ∣ c ∣₂) ≡ 0ₕ∙ 60)
    (live₂ : fst t₂ ∣ a ∣₂ ≡ true) (live₃ : fst t₃ ∣ b ∣₂ ≡ true)
    (live₄ : fst t₄ ∣ c ∣₂ ≡ true) (live₄₁ : fst t₄₁ ∣ c ∣₂ ≡ true) where
    private
      module A = BinaryCohomologyCorrection.On W 52 a t₂ live₂
        using (cleared; correct; move; preserves; reads)
      module B = BinaryCohomologyCorrection.On W 53 b t₃ live₃
        using (cleared; correct; move; preserves; reads)
      module C = BinaryCohomologyCorrection.On W 54 c t₄ live₄
        using (cleared; clears; correct; move; preserves; reads)
      module E = AbGroupStr (snd (H W 60))
      module Criterion = ProbeRotationCriterion.Over W ψ kills using (module On)

    module On (u : W →∙ M) where
      x = entry 2 ∘∙ u
      y = entry 3 ∘∙ u
      z = entry 4 ∘∙ u
      x′ = A.correct x
      y′ = B.correct y
      z′ = C.correct z
      adjusted : W →∙ M
      fst adjusted s = fst x′ s , fst y′ s , fst z′ s
      snd adjusted i = snd x′ i , snd y′ i , snd z′ i

      private
        abstract
          lift₂ : coHomFun∙ 52 adjusted ∣ entry 2 ∣₂ ≡ A.move ∣ x ∣₂
          lift₂ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl) ∙ A.reads x
          lift₃ : coHomFun∙ 53 adjusted ∣ entry 3 ∣₂ ≡ B.move ∣ y ∣₂
          lift₃ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl) ∙ B.reads y
          lift₄ : coHomFun∙ 54 adjusted ∣ entry 4 ∣₂ ≡ C.move ∣ z ∣₂
          lift₄ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl) ∙ C.reads z

          to-exp : (h : W →∙ M) → coHomFun∙ 60 h value ≡
            expression (coHomFun∙ 53 h ∣ entry 3 ∣₂) (coHomFun∙ 54 h ∣ entry 4 ∣₂)
          to-exp h = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)

      abstract
        first : SqRed⁺ 52 1 (coHomFun∙ 52 adjusted ∣ entry 2 ∣₂) ≡ SqRed⁺ 52 1 ∣ x ∣₂
        first = cong (SqRed⁺ 52 1) lift₂ ∙ A.preserves (SqRed⁺Hom 52 1) low₂ ∣ x ∣₂
        second : SqRed⁺ 53 2 (coHomFun∙ 53 adjusted ∣ entry 3 ∣₂) ≡ SqRed⁺ 53 2 ∣ y ∣₂
        second = cong (SqRed⁺ 53 2) lift₃ ∙ B.preserves (SqRed⁺Hom 53 2) low₃ ∣ y ∣₂

        third : coHomFun∙ 60 adjusted value ≡ coHomFun∙ 60 u value
        third = to-exp adjusted ∙ cong₂ expression lift₃ lift₄
          ∙ cong₂ E._+_ (B.preserves
              (compGroupHom (SqRed⁺Hom 53 1) (compGroupHom (SqRed⁺Hom 54 2) (SqRed⁺Hom 56 4)))
              first₃ ∣ y ∣₂)
            (cong₂ E._+_ (C.preserves (compGroupHom (SqRed⁺Hom 54 1) (SqRed⁺Hom 55 5)) zero₄ ∣ z ∣₂)
              (B.preserves (SqRed⁺Hom 53 7) second₃ ∣ y ∣₂))
          ∙ sym (to-exp u)

        vanishes : SqRed⁺ 52 1 ∣ x ∣₂ ≡ 0ₕ∙ 53 → SqRed⁺ 53 2 ∣ y ∣₂ ≡ 0ₕ∙ 55 →
          fst t₄₁ ∣ z ∣₂ ≡ fst t₄ ∣ z ∣₂ →
          (w : fst (H M 59)) → fst ψ (coHomFun∙ 59 adjusted w) ≡ false
        vanishes p q e = Criterion.On.criterion adjusted (first ∙ p) (second ∙ q)
          (cong (fst t₂) lift₂ ∙ A.cleared ∣ x ∣₂)
          (cong (fst t₃) lift₃ ∙ B.cleared ∣ y ∣₂)
          (cong (fst t₄₁) lift₄ ∙ C.clears t₄₁ live₄₁ ∣ z ∣₂ e)
          (cong (fst t₄) lift₄ ∙ C.cleared ∣ z ∣₂)
