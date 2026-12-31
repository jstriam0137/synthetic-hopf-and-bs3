{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySixthTernary where

-- The two ternary coordinates in π₂₆(S⁶) come from the suspended
-- fifth-sphere generator and the James commutator on α₄(11).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
open import ChosenCharts using (C; _⊕_)
import PrimeTransfer
import PrimePairTransfer
import OddJamesSuspension
import OddGraph15
import FifteenNinth
import FifteenCubicMark
import TwentyFifthTernary as Lower

module J = OddJamesSuspension.At 1 3 (inverse 3 2 2 1 refl) 19
open J public using (comm; E; axis) renaming (Target to G)

private
  module Upper = PrimeTransfer.Along 3 FifteenNinth.comm J.high-comm (OddGraph15.E² 6)
    (OddGraph15.From9.lift 3 (inverse 3 2 2 1 refl)) FifteenNinth.reduced using (equivalence; target)
  module Pair = PrimePairTransfer.At 3 J.low-comm J.high-comm comm E axis J.square
    Lower.reduced Upper.target
  e = compGroupEquiv FifteenCubicMark.nine Upper.equivalence
  module Marked = Pair.Marked Lower.chart e using (chart; first; second)

open Pair public using (reduced; reduce) renaming (module Z to Primary)
open Marked public using (chart)
suspended = fst E Lower.value
α₄ = fst (fst (fst e) fone)
commutator = fst axis α₄

abstract
  first : fst (fst (fst chart) (fone , fzero)) ≡ suspended
  first = Marked.first fone ∙ cong (fst E) Lower.marked

  second : fst (fst (fst chart) (fzero , fone)) ≡ commutator
  second = Marked.second fone

twenty-six-six : GroupEquiv (C 3 ⊕ C 3) Primary.group
twenty-six-six = chart
