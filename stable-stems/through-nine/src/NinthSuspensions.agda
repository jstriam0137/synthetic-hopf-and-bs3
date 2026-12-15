{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthSuspensions where

-- Ninth-stem equivalences, with all coordinates coming from the same
-- Moore representative. The general methods are exposed separately.
import MooreStems
import FiveClassification
import SixClassification
import EleventhCoset
import TodaCoset
import TodaIndeterminacy
import JamesCupLift
import JamesWordClasses
import LoopSphereClasses
import SuspensionColumns
import SuspensionRestriction

module Previous where
  open MooreStems public
module Five where
  open FiveClassification public
module Six where
  open SixClassification public
module Eleven where
  open EleventhCoset public

module Toda where
  open TodaIndeterminacy public
module Coset where
  open TodaCoset public
module CupLift where
  open JamesCupLift public
module Words where
  open JamesWordClasses public
module Coordinates where
  open LoopSphereClasses public
module Columns where
  open SuspensionColumns public
module Restriction where
  open SuspensionRestriction public
