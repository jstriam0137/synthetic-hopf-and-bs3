{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemChoices where

open import StemThirteen public

import FreeCell
import CubicTerminal
import CubicCoefficient
import FifthInvolutionCriterion
import ThirteenRelation
import ThirteenSplitting
import ThirteenSeven

module FillingComponents where
  module ThirdCell = FreeCell
  module Cubic = CubicTerminal
  module Coefficient = CubicCoefficient
  module Quadratic = FifthInvolutionCriterion

module ThirteenStabilization where
  module Relation = ThirteenRelation
  module Splitting = ThirteenSplitting
  module Seven = ThirteenSeven
