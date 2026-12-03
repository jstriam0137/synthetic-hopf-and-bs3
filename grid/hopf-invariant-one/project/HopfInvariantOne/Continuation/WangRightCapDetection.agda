{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangRightCapDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.MilnorBigraded as M
import HopfInvariantOne.Algebra.MilnorBigradedProduct as Cup
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Generator
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.NativeRightBarCap as Cap
import HopfInvariantOne.Continuation.WangDetectedDiagonal as Coeff
import HopfInvariantOne.Continuation.WangQuarticBarCycle as Quartic

module At (range : G.Cutoffs) (r : ℕ) where
  private
    module Q = Quartic.At range r using (module Q; character)
    module W = Wang.At r using (expected; target-degree)
    i = W.target-degree
    j = MP.twoPower (5 + r)
    d = i + j
    module B = Bar.In range using (B; boundary)
    module A = M.Cohomology i 2
    module R = M.Cohomology j 0
    module P = Cup.Construction i j 2 0 using (cycleProduct; product; class-product)

  module On (z : B.B d 4 .fst) (cycle : B.boundary d 3 .fst z ≡ AbGroupStr.0g (B.B d 3 .snd))
    (hit : Q.character .fst z ≡ true) (α : A.Cycles .fst) (β : R.Cycles .fst) where
    private
      module V = Coeff.Coefficient.At range 3 d z cycle using (quotient; on-class)
      module C = Cap.At range i j (β .fst) using (reduced; paired; module Cycle)
    capped : B.B i 3 .fst
    capped = C.reduced 3 .fst z
    abstract
      closed : B.boundary i 2 .fst capped ≡ AbGroupStr.0g (B.B i 2 .snd)
      closed = C.Cycle.chain (β .snd) 2 z
        ∙ cong (C.reduced 2 .fst) cycle ∙ IsGroupHom.pres1 (C.reduced 2 .snd)
      detects : A.class α ≡ W.expected → R.class β ≡ Generator.class (5 + r) →
        G.In.At.comparison range 3 i .fst .fst (α .fst) .fst capped ≡ true
      detects left right = C.paired 3 (α .fst) z ∙ sym (V.on-class (P.cycleProduct α β))
        ∙ cong (V.quotient .fst) (sym (P.class-product α β) ∙ cong₂ P.product left right
                                   ∙ sym Q.Q.class-computes)
        ∙ V.on-class Q.Q.cycle ∙ hit
