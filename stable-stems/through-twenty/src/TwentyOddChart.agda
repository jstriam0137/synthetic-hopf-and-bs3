{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyOddChart where

-- The exceptional prime at the end of the preceding stem has
-- disappeared. Only the marked cubic class survives at odd primes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (inverse)
open import ChosenCharts using (C)
open import StableInduction using (V)
open import PositiveStableFiniteness using (generated)
open import HigherBinary using (module Stem20)
import SingleOddPrimary
import TwentyFive
import TwentySeven
import TwentyOddTernary

open import TwentyPrimeRange using (module Only; module High; module Gap)

module J = TwentyOddTernary.Stable
private
  module A = SingleOddPrimary.For (V 20) 3 3 (inverse 3 2 2 1 refl)
  module B = Only (Stem.G 20 0) (TwentyFive.stable 0) (TwentySeven.stable 0) (Gap.stable 0)
    (λ i h → High.stable i h 0)
  module X = A.Given (generated 20) Stem20.halves B.outside

chart : GroupEquiv (C 3) Stem20.A.L
chart = compGroupEquiv J.chart (X.simple J.reduced)

abstract
  marked : fst (fst (fst chart) fone) ≡ J.generator
  marked = J.marked
