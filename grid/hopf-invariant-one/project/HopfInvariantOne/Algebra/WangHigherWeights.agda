{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangHigherWeights where

-- The third May E₂ group in internal degree 1+2^k has zero homology
-- in every weight above three, uniformly for k ≥ 5. An occupied weight
-- is dispatched by its actual source basis, avoiding parity assumptions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevelRespectEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq; lt; gt)
import Cubical.Data.Nat.Order as Ord
open import Cubical.Data.Empty as Empty
open import Cubical.Data.FinSet using (isFinSet→Dec∥∥)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangThirdMayFamilies as F
import HopfInvariantOne.Algebra.WangThirdMayIndex as Index
import HopfInvariantOne.Algebra.WangThirdMayWeights as Weights
import HopfInvariantOne.Algebra.WangWeightCases as Cases
import HopfInvariantOne.Algebra.WangForkVanishes as Fork
import HopfInvariantOne.Algebra.WangOddSquareVanishes as Square
import HopfInvariantOne.Algebra.WangExceptionalCycles as Three
import HopfInvariantOne.Algebra.WangMiddleVanishes as Middle
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as EmptyBasis
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.ScalarCycleQuotientBound as Quot
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Page

private
  two = λ (n : ℕ) → n + n
  four = λ (n : ℕ) → two (two n)

module At (d r : ℕ) (degree : d ≡ F.At.d (suc r)) where
  private
    k = 5 + r
    module W = Weights.At (suc r)
    module Q (p : ℕ) = Page.InDegree.Page d p 1
  Vanish : ℕ → Type₀
  Vanish p = (x : Q.Homology p .fst) → x ≡ Q.Hg.0g p

  module Above (q : ℕ) where
    private
      w = 4 + q
      p = 3 + q
      module M = Tri.Construction d p 2
      module I = Index.InDegree d (suc r) p degree
      move : (t : ℕ) → w ≡ suc t → Vanish t → Vanish p
      move t h = subst Vanish (sym (N.injSuc h))
      module Case = Cases.At r q
      realize : Case.Choice → Vanish p
      realize (Case.first h) = move (10 + two r) h (Fork.Initial.vanish d r degree)
      realize (Case.shared h) = move (8 + two r) h (Middle.At.vanish d r degree)
      realize (Case.odd-square h) = move (16 + four r) h (Square.At.vanish d r degree)
      realize (Case.mixed h) = move (12 + four r) h (Three.At.vanish d r degree)
      realize (Case.inside a b e h) = move (4 + two b) h (Fork.Interior.vanish d a b (degree ∙ cong F.At.d (sym e)))
      classify : Dec PT.∥ I.Index ∥₁ → Vanish p
      classify (yes i) = PT.rec (isPropΠ (λ x → Q.Hg.is-set p x (Q.Hg.0g p)))
        (λ z → realize (Case.occupied (I.label z) (W.Actual.constraint d p degree z))) i
      classify (no empty) = Quot.Construction.quotient-zero (Page.InDegree.complex d p 1)
        λ x → Q.cycle≡ p (isContr→isProp (isOfHLevelRespectEquiv 0 (M.equivalence .fst)
          (EmptyBasis.Construction.empty-support M.Index AC.Scalars (λ v → empty PT.∣ v ∣₁))) _ _)

    vanish : Vanish p
    vanish = classify (isFinSet→Dec∥∥ M.finite)
