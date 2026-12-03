{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.CubicMayLeading where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.CubicOrderedLift as Cubic
import HopfInvariantOne.Algebra.MilnorCubicRelations as C
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.ScalarIndicator as Indicator
import HopfInvariantOne.Algebra.RectangularAtomicGrading as Grade
import HopfInvariantOne.Algebra.WangCobarFilteredCycles as Layer
import HopfInvariantOne.Continuation.CubicMayTriple as Word

private
  lhs : ∀ s → (s + s) + ((s + s) + (s + s)) ≡ 3 · (s + s)
  lhs s = solveℕ!
  rhs : ∀ s → s + (s + ((s + s) + (s + s))) ≡ 3 · (s + s)
  rhs s = solveℕ!
  gap : ∀ m → suc m + (suc m + suc m) ≡ suc (m + (m + suc (suc m)))
  gap m = solveℕ!

-- A genuine cubic cobar boundary has nonzero first-page leading class.
-- The two ordered monomials have different sums of their Frobenius indices.
module At (m : ℕ) where
  j = suc m
  d = 3 · CF.twoPower j
  private
    module F = Layer.InDegree d
    module Left = Word.At d j j j (lhs (CF.twoPower m))
    module Right = Word.At d m m (suc j) (rhs (CF.twoPower m))
    module T = Tri.Construction d 2 2
    module G = AbGroupStr (F.A.FirstPagePositive 3 2 .snd)
    module Raw = AbGroupStr (Full.A 3 .snd)
    score : T.Index → ℕ
    score i = Grade.sumCounts (d · d) (λ t → W.Rectangle.coordinates d d t .snd) (i .fst)
    flag : T.Index → Type₀
    flag i = score i ≡ j + (j + j)
    module I = Indicator.Construction T.Index flag (λ i → N.discreteℕ (score i) (j + (j + j)))
    e = T.equivalence
    read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) I.evaluate
    at-basis : (i : T.Index) → read .fst (e .fst .fst (T.Basis.basis i .fst true))
      ≡ I.evaluate .fst (T.Basis.basis i .fst true)
    at-basis i = cong (I.evaluate .fst) (retEq (e .fst) _)
    on-left : read .fst (F.leading 3 .fst Left.filtered) ≡ true
    on-left = cong (read .fst) (sym Left.leads) ∙ at-basis Left.index ∙ I.included Left.index Left.score
    on-right : read .fst (F.leading 3 .fst Right.filtered) ≡ false
    on-right = cong (read .fst) (sym Right.leads) ∙ at-basis Right.index ∙ I.excluded Right.index
      (λ hit → N.sucn≠n (sym (gap m) ∙ sym hit ∙ Right.score))
  z : F.K.Cycles 3 .fst
  z = F.K.Zg._+_ 3 Left.filtered Right.filtered
  filling : BG.N d 2 .fst
  filling = Cubic.Construction.explicit-source m .fst
  abstract
    boundary : BG.d d 2 .fst filling ≡ z .fst .fst
    boundary = kerGroup≡ (BG.discard d 3) (kerGroup≡ (MN.Normalized.tests 3)
      (cong (Full.d 2 .fst) (Cubic.Construction.explicit-source m .snd) ∙ C.cubic-ordered-boundary m
        ∙ cong₂ Raw._+_ (sym Left.raw) (sym Right.raw)))
    leading-nonzero : ¬ (F.leading 3 .fst z ≡ G.0g)
    leading-nonzero vanishes = false≢true (sym (IsGroupHom.pres1 (read .snd)) ∙ sym (cong (read .fst) vanishes)
      ∙ cong (read .fst) (IsGroupHom.pres· (F.leading 3 .snd) Left.filtered Right.filtered)
      ∙ IsGroupHom.pres· (read .snd) (F.leading 3 .fst Left.filtered) (F.leading 3 .fst Right.filtered)
      ∙ cong₂ (AbGroupStr._+_ (AC.Scalars .snd)) on-left on-right)
