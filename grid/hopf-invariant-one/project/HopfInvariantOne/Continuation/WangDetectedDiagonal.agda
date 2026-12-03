{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangDetectedDiagonal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.ScalarHomologyFunctional as Functional
import HopfInvariantOne.Algebra.MilnorBigraded as M
import HopfInvariantOne.Algebra.MilnorBigradedProduct as Cup
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Generator
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualOperationBarDuality as Dual
import HopfInvariantOne.Geometry.FreeBarCupEvaluation as Eval
import HopfInvariantOne.Geometry.NormalizedBarFrontReadout as Read
import HopfInvariantOne.Geometry.WangNormalizedBarComponents as Cuts
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Continuation.ProductWangComparison as Comparison
import HopfInvariantOne.Continuation.WangQuarticBarCycle as Quartic

module Coefficient (range : Grading.Cutoffs) (n d : ℕ) where
  private module B = Bar.In range d using (B; boundary)
  module At (z : B.B (suc n) .fst) (cycle : B.boundary n .fst z ≡ AbGroupStr.0g (B.B n .snd)) where
    private
      chart = Grading.In.At.comparison range (suc n) d
      functional : AbGroupHom (M.N d (suc n)) Scalars
      functional .fst x = chart .fst .fst x .fst z
      functional .snd = makeIsGroupHom λ x y → cong (λ h → h .fst z) (IsGroupHom.pres· (chart .snd) x y)
      kills : (x : M.N d n .fst) → functional .fst (M.d d n .fst x) ≡ AbGroupStr.0g (Scalars .snd)
      kills x = cong (λ h → h .fst z) (Dual.At.dual-chain range n d x)
        ∙ cong (χ .fst) cycle ∙ IsGroupHom.pres1 (χ .snd)
        where χ = Grading.In.At.comparison range n d .fst .fst x
    open Functional.Construction (M.complex d n) functional kills public using (quotient; on-class)

module At (range : Grading.Cutoffs) (r : ℕ) where
  private
    module Q = Quartic.At range r using (module Q; character)
    module W = Wang.At r using (expected; target-degree)
    i = W.target-degree
    j = MP.twoPower (5 + r)
    d = i + j
    module A = M.Cohomology i 2
    module B = M.Cohomology j 0
    module T = M.Cohomology d 3
    module P = Cup.Construction i j 2 0 using (cycleProduct; product; class-product)
    module F = Bar.In range d using (B; boundary; unit-leading)
    module D = Cuts.In range i j using (module Left)
  module On (z : F.B 4 .fst) (cycle : F.boundary 3 .fst z ≡ AbGroupStr.0g (F.B 3 .snd))
    (hit : Q.character .fst z ≡ true) where
    private
      module V = Coefficient.At range 3 d z cycle using (quotient; on-class)
      word = F.unit-leading 4 .fst z
    module From (α : A.Cycles .fst) (β : B.Cycles .fst) where
      private module R = Read.In.Read range 3 1 i j (α .fst) (β .fst) using (read)
      coefficient = R.read .fst (D.Left.diagonal .fst word)
      abstract
        detects : A.class α ≡ W.expected → B.class β ≡ Generator.class (5 + r) → coefficient ≡ true
        detects left right = Comparison.At.Named.left range i j (α .fst) (β .fst) word
          ∙ Eval.In.Term.evaluate range 4 d (P.cycleProduct α β .fst) word
          ∙ sym (V.on-class (P.cycleProduct α β))
          ∙ cong (V.quotient .fst) (sym (P.class-product α β) ∙ cong₂ P.product left right
                                   ∙ sym Q.Q.class-computes)
          ∙ V.on-class Q.Q.cycle ∙ hit
