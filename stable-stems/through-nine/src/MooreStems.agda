{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreStems where

-- The low classification and stable bracket are constructed independently.
-- MooreToda compares them after passing to the first stable sphere.
import MuClassification
import MuReadout
import EleventhStemCandidate
import FifteenthStemCandidate
import MarkedCompanionMoore
import MarkedSigmaSquare

module Low where
  open MuClassification public
module Stable where
  open MuReadout public
module Eleven where
  open EleventhStemCandidate public
module Fifteen where
  open FifteenthStemCandidate public
module Moore where
  open MarkedCompanionMoore public
module Square where
  open MarkedSigmaSquare public
