{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffSourceInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Geometry.OrientedCanonicalCutoffZigzag as Orient
import HopfInvariantOne.Geometry.CanonicalCutoffOverFirst as Cut
import HopfInvariantOne.Continuation.BelowCutoffGradedInjection as Grade

private
  degree : (r : ℕ) → (54 + r) + 16 ≡ r + 70
  degree r = solveℕ!

module At (r w : ℕ) (room : w ≤ 53 + r) (within : 17 ≤ w) where
  private
    module C = Orient.At r w room within using (Base; High; module Given)
  module On (old : C.Base) (wide : C.High) (joint : C.Given.Joint old wide) where
    private
      fixed = joint .snd .fst
      module E (n : ℕ) = Cut.At.Given.R.On.Early (53 + r) w 17 room within wide (joint .fst) (fixed .fst) n
        using (sourceHomologyMap)
      module Gr = Grade.At.On (52 + r) w 17 room within wide (joint .fst) fixed using (module Grade)
    abstract
      injective : isInjective (E.sourceHomologyMap (r + 70))
      injective = subst (λ n → isInjective (E.sourceHomologyMap n)) (degree r) (Gr.Grade.injective 16 (1 , refl))
