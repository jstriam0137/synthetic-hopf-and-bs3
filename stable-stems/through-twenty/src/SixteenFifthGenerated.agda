{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenFifthGenerated where

-- Generation in the sixteenth diagonal on S⁵ from the preceding chart.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (≤-+-transʳ; <-irrefl)
import Cubical.Data.Empty as ⊥
import Cubical.HITs.PropositionalTruncation as T
open import StableStems.ClassicalLow using (first)
open import SecondStem using (second-stem)
open import StableStems.Third using (third-stem)
open import UnstableClient using (nine-five; ten-five; eleven-five; twelve-five)
open import LowClassification using (thirteen-five)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import TwelfthSummary using (module Coordinates)
open import StemComplete using (coordinates)
open import ThirteenBottomComplete using (eighteen-five)
open import FourteenFifthComplete using (nineteen-five)
open import FiniteStableGroups using (along; finite)
open import FiniteUnstableGeneration using (module Sphere; mere; _⊗_)
open import GeneratedFrames using (Generated)

import FifteenFifthIntegral as Prior
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import FifteenFifthInclusion using (A₅)

module F = Sphere 3
V = F.G 16
Previous = T.∥ GroupEquiv Prior.P A₅ ∥₁

private
  module A = All complete
  two = finite 2
  K = two ⊗ two
  P = two ⊗ K

module At (previous : Previous) where
  charts : F.Inputs 16
  charts 0 _ = along (fst (first 2)) two
  charts 1 _ = along (fst (second-stem 1)) two
  charts 2 _ = along (fst (third-stem 0)) (finite 24)
  charts 3 _ = along (fst nine-five) two
  charts 4 _ = along (fst ten-five) two
  charts 5 _ = along (fst eleven-five) two
  charts 6 _ = along (fst twelve-five) (finite 30)
  charts 7 _ = along (fst thirteen-five) two
  charts 8 _ = along (fst A.fourteen-five) P
  charts 9 _ = along (fst A.fifteen-five) ((finite 8 ⊗ two) ⊗ finite 9)
  charts 10 _ = along (fst A.sixteen-five) (K ⊗ finite 504)
  charts 11 _ = along (fst (Coordinates.seventeen-five (coordinates complete))) P
  charts 12 _ = along (fst eighteen-five) ((finite 3 ⊗ two) ⊗ two)
  charts 13 _ = mere (T.map fst nineteen-five) (K ⊗ finite 3)
  charts 14 _ = mere (T.map fst previous) (K ⊗ finite 3 ⊗ finite 5)
  charts (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc j))))))))))))))) p =
    ⊥.rec (<-irrefl (≤-+-transʳ {m = 17} {k = j} p))

abstract

  generated : Previous → Generated V
  generated previous = F.generated 16 (At.charts previous)
