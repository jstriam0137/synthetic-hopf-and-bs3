{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenUnstableGenerated where

-- At S⁵, S⁷ and S¹¹ the previous diagonal is divisible by 3.
-- The resulting finite sets extend its tables without any choices.
open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base using (isFinSet)
open import GeneratedFrames using (Generated)
open import SeventeenUnstableGenerated using (module F; module S; module E; below-five; below-seven; below-eleven)
import FiniteSphere
import SeventeenCubic as C

module Five = FiniteSphere.At 3 17 below-five
module Seven = FiniteSphere.At 5 17 below-seven
module Eleven = FiniteSphere.At 9 17 below-eleven

abstract
  previous-five : isFinSet (fst (F.G 17))
  previous-five = Five.finite 1 C.five

  previous-seven : isFinSet (fst (S.G 17))
  previous-seven = Seven.finite 1 C.seven

  previous-eleven : isFinSet (fst (E.G 17))
  previous-eleven = Eleven.finite 1 C.eleven

  five : Generated (F.G 18)
  five = Five.generate 1 C.five

  seven : Generated (S.G 18)
  seven = Seven.generate 1 C.seven

  eleven : Generated (E.G 18)
  eleven = Eleven.generate 1 C.eleven
