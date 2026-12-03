{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMayStandardCycle where

-- A genuine filtration-three lift of the generating May word.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.WangCobarFilteredCycles as Layer
import HopfInvariantOne.Algebra.WangMinimalMayWords as Words
import HopfInvariantOne.Algebra.WangMinimalMayPage as First
import HopfInvariantOne.Algebra.AtomicPermanentCycles as Permanent
import HopfInvariantOne.Algebra.AtomicWordLifts as Lift
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W

module InDegree (d j : ℕ) (eq : d ≡ Words.degree j) where
  private
    module C = Layer.InDegree d using (module K; module F; module A; actual; leading)
    module F = First.InDegree d j eq using (target-word; equivalence; generator)
    w = Words.word (Words.standard j)
    module L = Lift.Construction d 3 3 w (Words.standard-degree j ∙ sym eq) refl
    module P = Permanent.Construction d 2 2 F.target-word (L.boundary-if-uncut refl) using (filtered; cycle)
    leading = C.leading 3

  target-cycle : C.K.Cycles 3 .fst
  target-cycle = P.filtered , kerGroup≡ (C.F.discard 3 4) (P.cycle .snd)

  abstract
    target-leads : F.equivalence .fst .fst true ≡ leading .fst target-cycle
    target-leads = F.generator ∙ cong (C.A.Cohomology.class 3 2) (C.A.Cohomology.cycle≡ 3 2 refl)

  target-raw : target-cycle .fst .fst .fst .fst ≡ W.poly 3 w
  target-raw = L.raw

