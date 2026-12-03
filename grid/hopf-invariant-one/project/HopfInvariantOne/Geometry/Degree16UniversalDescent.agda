{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree16UniversalDescent where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.DyadicSpanReflection as Span
import HopfInvariantOne.Geometry.ShiftedSquareGroupRead as Shift
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.EMStableSquareRead as Step
import HopfInvariantOne.Geometry.Degree16EMBoundaryRead as Boundary
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
open Gr.SquareMap
open Gr.SquareGroups

K = EM∙ ℤ/2
M : ℕ → Gr.SquareGroups
M n = R.CohomologySquares (K n)
private
  fund : (n : ℕ) → coHomRed n ℤ/2 (K n)
  fund n = ST.∣ idfun∙ (K n) ∣₂
  moved : (n : ℕ) → M n .groups (n + 0) .fst
  moved n = subst (λ d → M n .groups d .fst) (sym (+-zero n)) (fund n)
root : (n : ℕ) → Span.shiftBy n (M n) .groups 0 .fst
root n = Shift.inflate n 0 (M n) (moved n)
Covers : ℕ → Type₀
Covers n = Span.At.Covers (Span.shiftBy n (M n)) (root n)

module One (k : ℕ) where
  private
    n = suc k
    f = Step.At.read k
    natural : (d : ℕ) (p : n ≡ d) →
      f .component d .fst (subst (λ q → M (suc n) .groups (suc q) .fst) p (fund (suc n)))
      ≡ subst (λ q → M n .groups q .fst) p (fund n)
    natural d = J (λ d p → f .component d .fst (subst (λ q → M (suc n) .groups (suc q) .fst) p (fund (suc n)))
      ≡ subst (λ q → M n .groups q .fst) p (fund n))
      (cong (f .component n .fst) (transportRefl (fund (suc n))) ∙ Step.At.fundamental k ∙ sym (transportRefl (fund n)))
    fixed : f .component (n + 0) .fst (moved (suc n)) ≡ moved n
    fixed = natural (n + 0) (sym (+-zero n))
    same : Span.shiftMap n f .component 0 .fst (root (suc n)) ≡ root n
    same = Shift.preserves n 0 f (moved (suc n)) ∙ cong (Shift.inflate n 0 (M n)) fixed
  transfer : ((x y : coHomRed (suc (n + 16)) ℤ/2 (K (suc n))) → f .component (n + 16) .fst x ≡ f .component (n + 16) .fst y → x ≡ y) → Covers n → Covers (suc n)
  transfer inj = Span.Along.transfer (Span.shiftMap n f) (root (suc n)) (root n) same (Shift.reflects n 16 f inj)

private
  bound : (j : ℕ) → suc ((17 + j) + 16) ≤ (17 + j) + (17 + j)
  bound j = j , solveℕ!
abstract
  propagate : (j : ℕ) → Covers 17 → Covers (17 + j)
  propagate zero low = low
  propagate (suc j) low = One.transfer (16 + j) (Step.At.reflects (16 + j) ((17 + j) + 16) (bound j)) (propagate j low)
  cutoff : Covers 16 → Covers 60
  cutoff low = propagate 43 (One.transfer 15 Boundary.faithful low)
