{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyEighthTernary where

-- The additional ternary coordinate in π₂₈(S⁸) is the
-- James commutator on the normalized product α₁β₁.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
open import ChosenCharts using (C; _⊕_)
open import PrimeTransfer using (Reduced)
import PrimePairTransfer
import OddJamesSuspension
import CyclicSubgroupChart
import ThirteenComplete as Earlier
import TwentySeventhTernary as Lower

module J = OddJamesSuspension.At 2 3 (inverse 3 2 2 1 refl) 19
open J public using (comm; E; axis) renaming (Target to G)

private
  module Upper = CyclicSubgroupChart.At J.high-comm 1 0 2 refl Earlier.Base.chart
  abstract
    right : Reduced 3 J.High
    right x _ = Upper.A.period x
  module Pair = PrimePairTransfer.At 3 J.low-comm J.high-comm comm E axis J.square
    Lower.reduced right
  module Marked = Pair.Marked Lower.chart Upper.chart

open Pair public using (reduced; reduce) renaming (module Z to Primary)
open Marked public using (chart)
suspended = fst E Lower.generator
commutator = fst axis Earlier.αβ

abstract
  first : fst (fst (fst chart) (fone , fzero)) ≡ suspended
  first = Marked.first fone ∙ cong (fst E) Lower.marked

  second : fst (fst (fst chart) (fzero , fone)) ≡ commutator
  second = Marked.second fone ∙ cong (fst axis)
    (Upper.marked ∙ GroupStr.·IdR (snd J.High) _ ∙ Earlier.Base.marked)

twenty-eight-eight : GroupEquiv (C 3 ⊕ C 3) Primary.group
twenty-eight-eight = chart
