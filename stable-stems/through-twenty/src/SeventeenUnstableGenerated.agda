{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenUnstableGenerated where

-- The three input tables for finite generation in stem seventeen.
-- Each table stops immediately before the group being calculated.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (≤-+-transʳ; <-irrefl)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import MarkedSixth using (sixth-stem)
open import MarkedSeventh using (seventh-stem)
open import EighthClassification using (eighth-stem)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import TenthUnstable using (twenty-one-eleven)
open import StemComplete using (module Twelve)
open import ThirteenUpperCharts using (twenty-four-eleven)
open import FourteenSevenEleven using (twenty-one-seven; twenty-five-eleven)
open import FifteenFifthMarked using (twenty-five)
open import FifteenMiddle using (twenty-two-seven; twenty-six-eleven)
open import SixteenLowCharts using (twenty-one-five)
open import SixteenFifthMono using (twenty-three-seven)
open import SixteenEleven using (twenty-seven-eleven)
open import FiniteUnstableGeneration using (mere; _⊗_)
open import FiniteStableGroups using (along; finite; contractible)
open import GeneratedFrames using (Generated)
import SixteenFifthGenerated as L
import SixteenSevenGenerated as M
import UnstableInduction

module F = UnstableInduction.At 3
module S = UnstableInduction.At 5
module E = UnstableInduction.At 9
private
  module A = All complete
  two = finite 2
  K = two ⊗ two
  P = two ⊗ K

  forms : E.Inputs 17
  forms 0 _ = along (fst (first 8)) two
  forms 1 _ = along (fst (second-stem 7)) two
  forms 2 _ = along (fst (third-stem 6)) (finite 24)
  forms 3 _ = contractible (fourth-stem 5)
  forms 4 _ = contractible (fifth-stem 4)
  forms 5 _ = along (fst (sixth-stem 3)) two
  forms 6 _ = along (fst (seventh-stem 2)) (finite 240)
  forms 7 _ = along (fst (eighth-stem 1)) K
  forms 8 _ = along (fst (A.nine 0)) P
  forms 9 _ = along (fst twenty-one-eleven) (two ⊗ two ⊗ finite 3)
  forms 10 _ = along (fst A.twenty-two-eleven) (finite 504)
  forms 11 _ = along (fst Twelve.eleven) two
  forms 12 _ = along (fst twenty-four-eleven) ((two ⊗ finite 3) ⊗ two)
  forms 13 _ = mere (T.map fst twenty-five-eleven) (finite 16 ⊗ two)
  forms 14 _ = mere (T.map fst twenty-six-eleven) ((finite 16 ⊗ two) ⊗ finite 3 ⊗ finite 5)
  forms 15 _ = along (fst twenty-seven-eleven) two
  forms (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc j)))))))))))))))) p =
    Empty.rec (<-irrefl (≤-+-transʳ {m = 18} {k = j} p))

abstract
  below-five : F.Inputs 17
  below-five = F.add 16 (L.At.charts T.∣ twenty-five ∣₁) (along (fst twenty-one-five) K)

  below-seven : S.Inputs 17
  below-seven = S.add 16 (M.At.charts twenty-one-seven twenty-two-seven)
    (mere (T.map fst twenty-three-seven) (two ⊗ P))

  below-eleven : E.Inputs 17
  below-eleven = forms

  five : Generated (F.G 17)
  five = F.generated 17 below-five

  seven : Generated (S.G 17)
  seven = S.generated 17 below-seven

  eleven : Generated (E.G 17)
  eleven = E.generated 17 below-eleven
