{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthHopf where

-- Ninth-stem coordinates through S⁹ and reusable exact-sequence,
-- cyclic detector and quotient arguments. Earlier methods, including
-- the general Toda bracket theorem, are available through Previous.
import NinthSuspensions
import SevenClassification
import HopfCoordinates
import SevenComparison
import SevenLift
import SevenLiftDeath
import SevenFibreExact
import SevenAlgebra
import SevenSplit
import BinaryQuotient

module Previous where
  open NinthSuspensions public
module Seven where
  open SevenClassification public
module EightAndNine where
  open HopfCoordinates public
module Comparison where
  open SevenComparison public
module LiftClass where
  open SevenLift public
module Death where
  open SevenLiftDeath public
module Exact where
  open SevenFibreExact public
module CyclicKernel = SevenAlgebra.Cyclic
module Split where
  open SevenSplit public
module Quotient where
  open BinaryQuotient public
