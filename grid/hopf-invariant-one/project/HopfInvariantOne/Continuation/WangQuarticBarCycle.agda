{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangQuarticBarCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.CobarFourProductWord as Four
import HopfInvariantOne.Algebra.WangCobarTargets as Wang
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Continuation.NonzeroBarPairing as Pairing

module At (range : Grading.Cutoffs) (r : ℕ) where

  module Q = Four.Construction 0 (3 + r) (3 + r) (5 + r)
  private
    module B = Bar.In range Q.degree
    module P = Pairing.At.Cycle range 3 Q.degree Q.cycle
      (λ zero → Wang.At.quartic-nonzero r (sym Q.class-computes ∙ zero))
  character = Grading.In.At.comparison range 4 Q.degree .fst .fst (Q.cycle .fst)

  -- The witness is a cycle in the actual operation bar complex, at the
  -- specified arity and internal degree. Its pairing is normalized to one.
  detects : PT.∥ Σ[ v ∈ B.B 4 .fst ]
    (B.boundary 3 .fst v ≡ AbGroupStr.0g (B.B 3 .snd)) × (character .fst v ≡ true) ∥₁
  detects = P.detects
