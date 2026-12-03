{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductWangComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import HopfInvariantOne.Algebra.MilnorBigraded as Milnor
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as Cup
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeBarCupEvaluation as Eval
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NormalizedBarFrontReadout as Reader
import HopfInvariantOne.Geometry.NormalizedBarWordCut as Cuts
import HopfInvariantOne.Geometry.WangNormalizedBarComponents as Wang
import HopfInvariantOne.Continuation.ProductWangReadout as Readout
import HopfInvariantOne.Continuation.ProductWholeComparison as Whole
import HopfInvariantOne.Continuation.ProductWordDiagonal as Word

import HopfInvariantOne.Continuation.ProductDepth as Shapes

module At (range : G.Cutoffs) where
  private module W = Cuts.In range using (Cuts; module Depth; module Advance)
  private module C = Word.At range using (cut)

  open Shapes.At range public using (module Depth)

  scalar : (n d : ℕ) → Milnor.N d n .fst → Bar.In.free-leading range d n .fst → Bool
  scalar n d α z = Eval.In.Term.E.chart range n d .fst .fst α .fst .fst z

  module Row (p q : ℕ) (chosen : W.Cuts (suc p) q) (canonical : chosen ≡ C.cut (suc p) q)
    (i j : ℕ) (α : Milnor.N i (suc p) .fst) (β : Milnor.N j q .fst) where
    private
      read : W.Cuts (suc p) q → Bar.In.free-leading range (i + j) (suc p + q) .fst → Bool
      read = λ c → Readout.At.Diagonal.read range i j (suc p) q c α β
    agrees : (z : Bar.In.free-leading range (i + j) (suc p + q) .fst) → read chosen z
      ≡ scalar (suc p + q) (i + j) (Cup.product i j (suc p) q α β) z
    agrees z = cong (λ c → read c z) canonical ∙ Whole.At.Compare.agrees range p q i j α β z

  module Named (i j : ℕ) where
    private
      d = i + j
      module D = Wang.In range i j
      read = Reader.In.Read.read range
    input : (α : Milnor.N i 1 .fst) (β : Milnor.N j 1 .fst) (z : Bar.In.free-leading range d 2 .fst)
      → read 1 1 i j α β .fst (D.Input.diagonal .fst z) ≡ scalar 2 d (Cup.product i j 1 1 α β) z
    input = Row.agrees 0 1 (W.Depth.first 1) (Depth.first 1) i j

    left : (α : Milnor.N i 3 .fst) (β : Milnor.N j 1 .fst) (z : Bar.In.free-leading range d 4 .fst)
      → read 3 1 i j α β .fst (D.Left.diagonal .fst z) ≡ scalar 4 d (Cup.product i j 3 1 α β) z
    left = Row.agrees 2 1 (W.Depth.third 1) (Depth.third 1) i j

    right : (α : Milnor.N i 1 .fst) (β : Milnor.N j 3 .fst) (z : Bar.In.free-leading range d 4 .fst)
      → read 1 3 i j α β .fst (D.Right.diagonal .fst z) ≡ scalar 4 d (Cup.product i j 1 3 α β) z
    right = Row.agrees 0 3 (W.Depth.first 3) (Depth.first 3) i j
