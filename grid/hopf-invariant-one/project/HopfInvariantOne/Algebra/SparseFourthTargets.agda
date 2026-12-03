{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseFourthTargets where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.MayWeightFourTargets as Targets
import HopfInvariantOne.Algebra.AtomicPermanentCycles as Atomic
import HopfInvariantOne.Algebra.MayAtomicClassCycles as Top
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.SparseFourthSurvivors as Pair
import HopfInvariantOne.Algebra.SparseFourthWords as Words
import HopfInvariantOne.Algebra.SparseFourthCycles as Cycles
import HopfInvariantOne.Algebra.MayLeadingDifference as Minus

module Construction (r : ℕ) where
  private
    module W = Words.Construction r using (d; module First; module Second; uncut₁; uncut₂)
    d = W.d
    module T = Targets.Construction d using (Target; cochain; top; represents; cycle; leads; value; difference; value-difference)
    module C = Top.Construction d 3 3 using (cochain; closed)
    module A = Atomic.Construction d 3 3 using (filtered)
    module S = Pair.Construction r using (firstCycle; secondCycle; first-coordinate; second-coordinate; first-first; second-second; first-second)
    module E = E₂.InDegree.Page d 3 2 using (module Hg)
  first second : T.Target
  first .T.cochain = A.filtered W.First.checked W.uncut₁
  first .T.top = C.cochain W.First.checked , C.closed W.First.checked
  first .T.represents = refl
  first .T.cycle = S.firstCycle
  first .T.leads = Cycles.Construction.first-representative r
  second .T.cochain = A.filtered W.Second.checked W.uncut₂
  second .T.top = C.cochain W.Second.checked , C.closed W.Second.checked
  second .T.represents = refl
  second .T.cycle = S.secondCycle
  second .T.leads = Cycles.Construction.second-representative r

  first-nonzero : ¬ (T.value first ≡ E.Hg.0g)
  first-nonzero e = true≢false (sym S.first-first ∙ cong (S.first-coordinate .fst) e ∙ IsGroupHom.pres1 (S.first-coordinate .snd))
  second-nonzero : ¬ (T.value second ≡ E.Hg.0g)
  second-nonzero e = true≢false (sym S.second-second ∙ cong (S.second-coordinate .fst) e ∙ IsGroupHom.pres1 (S.second-coordinate .snd))
  mixed-nonzero : ¬ (T.value (T.difference first second) ≡ E.Hg.0g)
  mixed-nonzero e = true≢false (sym S.first-first ∙ cong (S.first-coordinate .fst) first-equals-second ∙ S.first-second)
    where
    x = T.value first
    y = T.value second
    diff-zero = sym (T.value-difference first second) ∙ e
    first-equals-second : x ≡ y
    first-equals-second = sym (E.Hg.+IdR x) ∙ cong (E.Hg._+_ x) (sym (E.Hg.+InvL y))
      ∙ E.Hg.+Assoc x (E.Hg.- y) y ∙ cong (E.Hg._+ y) diff-zero ∙ E.Hg.+IdL y
