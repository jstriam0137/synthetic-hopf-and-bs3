{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangOddSquareVanishes where

-- At weight 4k−3, k ≥ 5, the sole possible column is
-- (0,2)(0,k−1)². Its nonzero cut makes the actual May E₂ group zero.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.List.Base using (map)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Empty as Empty
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.WangThirdMayWeights as Weight
import HopfInvariantOne.Algebra.WangThirdMayIndex as Index
import HopfInvariantOne.Algebra.WangThirdOriginalOrder as Orig
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Cut
import HopfInvariantOne.Algebra.WangSingleColumnVanishes as Single
import HopfInvariantOne.Algebra.MayEndpointBasisRows as Rows
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.IncreasingVertexGaps as Gap

private
  four : ℕ → ℕ
  four x = (x + x) + (x + x)
  probe : P.Four
  probe = (0 , 1) , (1 , 2) , (0 , 4) , (0 , 4)
  pattern-word : ℕ → R.Triple E.Arrow
  pattern-word r = Family.At.edges (suc r) Family.odd-square
  finite : (o : R.Order) → P.parity (P.read probe) (E.cuts (Cut.asList (R.order o (pattern-word 0)))) ≡ true
  finite R.abc = refl
  finite R.acb = refl
  finite R.bac = refl
  finite R.bca = refl
  finite R.cab = refl
  finite R.cba = refl
  low₀ : (r : ℕ) → Gap.Gap.embed 4 r 0 ≡ 0
  low₀ zero = refl
  low₀ (suc r) = cong (Gap.raise 4) (low₀ r)
  low₂ : (r : ℕ) → Gap.Gap.embed 4 r 2 ≡ 2
  low₂ zero = refl
  low₂ (suc r) = cong (Gap.raise 4) (low₂ r)
  high : (r : ℕ) → Gap.Gap.embed 4 r 4 ≡ 4 + r
  high zero = refl
  high (suc r) = cong (Gap.raise 4) (high r)
  lifted : (r : ℕ) → T.map₃ (E.Gap.embed 4 r) (pattern-word 0) ≡ pattern-word r
  lifted r i = (low₀ r i , low₂ r i) , (low₀ r i , high r i) , (low₀ r i , high r i)
  fork-bound : (r : ℕ) → (5 + (r + r)) + suc (1 + ((5 + r) + (5 + r))) ≡ 17 + four r
  fork-bound r = solveℕ!
  mixed-bound : (r : ℕ) → (7 + (r + r)) + suc ((5 + r) + (5 + r)) ≡ (17 + four r) + 1
  mixed-bound r = solveℕ!
  exc-bound : (r : ℕ) → 3 + suc (four (5 + r)) ≡ (17 + four r) + 7
  exc-bound r = solveℕ!

module At (d r : ℕ) (eq : d ≡ Family.At.d (suc r)) where
  private
    small = 15 + four r
    p = suc small
    w = suc p
    k = 5 + r
    module A = Family.At (suc r)
    module I = Index.InDegree d (suc r) p eq
    module O = Orig.At d (suc r) p eq
    module W = Weight.At (suc r)
    module Row = Rows.Construction d small 2 (E.Gap.project 4 r) probe
    read = P.Pullback.apply (E.Gap.project 4 r) probe

    identify : (f : Family.Family) → W.Weight w f → f ≡ Family.odd-square
    identify (Family.fork s) h = Empty.rec (<-irrefl (≤-trans (5 + (r + r) , fork-bound r) (subst (w ≤_) h ≤SumLeft)))
    identify (Family.left s) h = Empty.rec (<-irrefl (subst (suc (k + k) ≤_) h (7 + (r + r) , mixed-bound r)))
    identify (Family.right s) h = Empty.rec (<-irrefl (subst (suc (k + k) ≤_) h (7 + (r + r) , mixed-bound r)))
    identify Family.odd-square h = refl
    identify Family.mixed₁ h = Empty.rec (<-irrefl (subst (suc (four k) ≤_) h (3 , exc-bound r)))
    identify Family.mixed₂ h = Empty.rec (<-irrefl (subst (suc (four k) ≤_) h (3 , exc-bound r)))
    identify Family.mixed₃ h = Empty.rec (<-irrefl (subst (suc (four k) ≤_) h (3 , exc-bound r)))

    only : (i : I.Index) → I.label i ≡ Family.odd-square
    only i = identify (I.label i) (W.Actual.constraint d p eq i)
    unique : isProp I.Index
    unique i j = I.injective i j (only i ∙ sym (only j))

    row-value : (i : I.Index) → Row.energy i ≡ true
    row-value i = cong (λ z → P.parity read (E.cuts (Cut.asList z)))
      (z .snd ∙ cong (R.order o) (cong A.edges (only i))
        ∙ sym (T.map-order (E.Gap.embed 4 r) o (pattern-word 0) ∙ cong (R.order o) (lifted r)))
      ∙ P.Restrict.matrix 4 r probe (Cut.asList (R.order o (pattern-word 0))) ∙ finite o
      where
      z = O.ordered i
      o = z .fst

  open Single.At.WithRow d small (E.Gap.project 4 r) probe unique row-value public using (vanish)
