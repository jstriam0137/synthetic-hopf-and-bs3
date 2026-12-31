{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenGenerated where

-- Finite generation in stem fifteen from the lower stem charts.
-- The output is stated directly for the pointed-map definition.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (≤-+-transʳ; <-irrefl)
import Cubical.Data.Empty as ⊥
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; π'-comm)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import SecondStem using (second-stem)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import MarkedSixth using (sixth-stem)
open import StableStems.SeventhRange using (seventh-stem)
open import EighthClassification using (eighth-stem)
import ChosenCharts
import RimProjection
import TenthComplete
import TwelfthStable
import ThirteenComplete
import FourteenStable
open import FiniteApproximations using (product; FiniteType)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import GeneratedFrames using (Generated)
open import FiniteStableGroups using (Inputs; along; finite; contractible; stable)

private
  module Chosen = ChosenCharts.All RimProjection.complete
  pair : FiniteType (Fin 2 × Fin 2)
  pair n = product (finite 2 n) (finite 2 n)

  lower-stems : Inputs 15
  lower-stems 0 _ = along (fst (first 0)) (finite 2)
  lower-stems 1 _ = along (fst (second-stem 0)) (finite 2)
  lower-stems 2 _ = along (fst (third-stem 0)) (finite 24)
  lower-stems 3 _ = contractible (fourth-stem 0)
  lower-stems 4 _ = contractible (fifth-stem 0)
  lower-stems 5 _ = along (fst (sixth-stem 0)) (finite 2)
  lower-stems 6 _ = along (fst (seventh-stem 0)) (finite 240)
  lower-stems 7 _ = along (fst (eighth-stem 0)) pair
  lower-stems 8 _ = along (fst (Chosen.nine 0)) (λ n → product (finite 2 n) (pair n))
  lower-stems 9 _ = along (fst (TenthComplete.stable 0)) (finite 6)
  lower-stems 10 _ = along (fst (Chosen.eleven 0)) (finite 504)
  lower-stems 11 _ = contractible TwelfthStable.base
  lower-stems 12 _ = along (fst (ThirteenComplete.stable 0)) (finite 3)
  lower-stems 13 _ = along (fst FourteenStable.chart) pair
  lower-stems (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc j)))))))))))))) p =
    ⊥.rec (<-irrefl (≤-+-transʳ {m = 16} {k = j} p))

V = Group→AbGroup (Stem.G 15 0) (π'-comm 30 {A = S₊∙ 17})

abstract
  generated : Generated V
  generated = subst Generated (sym (fst (AbGroupPath V (πAb 30 (S₊∙ 17)))
    (GroupIso→GroupEquiv (π'Gr≅πGr 31 (S₊∙ 17))))) (stable 15 lower-stems)

-- Retain the lower finite presentations for the next induction step.
below : Inputs 15
below = lower-stems
