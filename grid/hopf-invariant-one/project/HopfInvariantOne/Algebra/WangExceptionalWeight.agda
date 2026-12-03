{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangExceptionalWeight where

-- At the exceptional weight 4k−7, k ≥ 5, every actual third-line
-- basis vector is one of the three columns of the exceptional minor.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.WangThirdMayIndex as Id
import HopfInvariantOne.Algebra.WangThirdMayWeights as W
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Cut

private
  twice : ℕ → ℕ
  twice x = x + x
  four : ℕ → ℕ
  four x = twice (twice x)
  derive-fork : (r : ℕ) → (1 + twice r) + (suc (1 + twice (5 + r))) ≡ 13 + four r
  derive-fork r = solveℕ!
  derive-mixed : (r : ℕ) → (3 + twice r) + suc (twice (5 + r)) ≡ (13 + four r) + 1
  derive-mixed r = solveℕ!
  derive-square : (r : ℕ) → 3 + suc ((13 + four r) + 3) ≡ four (5 + r)
  derive-square r = solveℕ!

module At (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  p = 12 + four r
  w = suc p
  k = 5 + r
  module I = Id.InDegree d (suc r) p degree
  label : Cut.Column → Family.Family
  label Cut.first = Family.mixed₁
  label Cut.second = Family.mixed₂
  label Cut.third = Family.mixed₃

  private
    reduce : (f : Family.Family) → W.At.Weight (suc r) w f → Σ[ c ∈ Cut.Column ] f ≡ label c
    reduce (Family.fork s) h = Empty.rec (<-irrefl (≤-trans (1 + twice r , derive-fork r)
      (subst (w ≤_) h ≤SumLeft)))
    reduce (Family.left s) h = Empty.rec (<-irrefl (subst (suc (twice k) ≤_) h (3 + twice r , derive-mixed r)))
    reduce (Family.right s) h = Empty.rec (<-irrefl (subst (suc (twice k) ≤_) h (3 + twice r , derive-mixed r)))
    reduce Family.odd-square h = Empty.rec (<-irrefl (subst (suc (w + 3) ≤_) (sym h) (3 , derive-square r)))
    reduce Family.mixed₁ _ = Cut.first , refl
    reduce Family.mixed₂ _ = Cut.second , refl
    reduce Family.mixed₃ _ = Cut.third , refl
  classify : (i : I.Index) → Σ[ a ∈ Cut.Column ] I.label i ≡ label a
  classify i = reduce (I.label i) (W.At.Actual.constraint (suc r) d p degree i)

  column : I.Index → Cut.Column
  column i = classify i .fst
  injective : (i j : I.Index) → column i ≡ column j → i ≡ j
  injective i j e = I.injective i j (classify i .snd ∙ cong label e ∙ sym (classify j .snd))
