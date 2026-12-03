{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicColorLift where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.AtomicWordLifts as Lift
import HopfInvariantOne.Algebra.EdgeEndpointCharges as Charge
import HopfInvariantOne.Algebra.AtomicEndpointScores as Count

module Construction (d k n : ℕ) (w : T.Word n)
  (de : S.sumWord n S.internalCost w ≡ d) (we : S.sumWord n S.mayCost w ≡ k)
  (f : ℕ → ℕ) (bit : (i : ℕ) → f i ≤ 1) where
  private
    module W = Lift.Construction d k n w de we
    module F = Charge.Potential f
    module B = Count.Construction d f bit
    a = W.checked .fst
    ends = B.ends-word n a ∙ cong (F.ends n) W.expanded
    starts = B.starts-word n a ∙ cong (F.starts n) W.expanded
  to-counts : F.Saturated n w → B.Saturated n (B.count n a)
  to-counts good = (ends ∙ good .fst) , (starts ∙ good .snd)
  from-counts : B.Saturated n (B.count n a) → F.Saturated n w
  from-counts good = (sym ends ∙ good .fst) , (sym starts ∙ good .snd)
