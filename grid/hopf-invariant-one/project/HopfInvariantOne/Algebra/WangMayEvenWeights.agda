{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMayEvenWeights where

-- Every third-line May basis word has weight 3 plus twice its total
-- excess length. This eliminates all positive even weights in both
-- actual May pages, uniformly in the internal degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.BooleanReflection using (odd)
import HopfInvariantOne.Algebra.LucasParity as Lucas
open import HopfInvariantOne.Algebra.MayBinaryWeight using (double-as-add)
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Support
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Second
import HopfInvariantOne.Algebra.ScalarCycleQuotientBound as Quot

excess : W.Word 3 → ℕ
excess ((a , _) , (b , _) , (c , _) , tt) = a + (b + c)

weight : (w : W.Word 3) → S.sumWord 3 S.mayCost w ≡ 3 + (excess w + excess w)
weight ((a , _) , (b , _) , (c , _) , tt) = calc a b c
  where
  calc : (a b c : ℕ) → suc (a + a) · 1 + (suc (b + b) · 1 + (suc (c + c) · 1 + 0))
    ≡ 3 + ((a + (b + c)) + (a + (b + c)))
  calc a b c = solveℕ!

private
  odd-not-even : (n m : ℕ) → suc (n + n) ≡ m + m → ⊥
  odd-not-even n m e = true≢false (sym (Lucas.odd-odd-double n)
    ∙ cong odd (cong suc (double-as-add n) ∙ e ∙ sym (double-as-add m)) ∙ Lucas.odd-double m)

even-absent : (t : ℕ) (w : W.Word 3) → S.sumWord 3 S.mayCost w ≡ 2 + (t + t) → ⊥
even-absent t w eq = odd-not-even (excess w) t (N.injSuc (N.injSuc (sym (weight w) ∙ eq)))

module InDegree (d : ℕ) where
  private
    module B = W.Rectangle d d
    module E = May.InDegree.Associated d
    no-first : (p : ℕ) → ((w : W.Word 3) → S.sumWord 3 S.mayCost w ≡ suc p → ⊥)
      → isContr (E.FirstPagePositive (suc p) 2 .fst)
    no-first p absent = isOfHLevelRespectEquiv 0 (Tri.Construction.equivalence d p 2 .fst)
      (Support.Construction.empty-support (Tri.Construction.Index d p 2) AC.Scalars λ i →
        let c = Ordered.Construction.canonical d p 2 i in
        absent (B.expand 3 (c .fst)) (sym (S.At.may d 3 (c .fst)) ∙ c .snd .snd))

  weight-one : isContr (E.FirstPagePositive 1 2 .fst)
  weight-one = no-first 0 (λ w e → N.snotz (N.injSuc (sym (weight w) ∙ e)))

  even-first : (t : ℕ) → isContr (E.FirstPagePositive (2 + (t + t)) 2 .fst)
  even-first t = no-first (1 + (t + t)) (even-absent t)

  module Even (t : ℕ) where
    private p = 1 + (t + t)
    module Q = Second.InDegree.Page d p 1
    vanish : (x : Q.Homology .fst) → x ≡ Q.Hg.0g
    vanish = Quot.Construction.quotient-zero (Second.InDegree.complex d p 1)
      λ x → Q.cycle≡ (isContr→isProp (even-first t) _ _)
