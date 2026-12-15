{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthStemPackage where

-- The marked groups, the two suspension maps and the spectrum comparison.
-- Keep earlier calculations and auxiliary constructions in their own namespaces.
import NinthHopf
import NineClassification
import MooreToda
import SphereThroughNine
import NineProducts
import NineWhitehead
import NineKernel
import NineDecomposables
import TenImage
import Epsilon

module Previous where
  open NinthHopf public
module Stable where
  open NineClassification public
module Coordinates where
  open NineClassification.Coordinates public
module Toda where
  open MooreToda public
module Spectrum where
  open SphereThroughNine public
module Products where
  open NineProducts public
module Whitehead where
  open NineWhitehead public
module Kernel where
  open NineKernel public
module Decomposables where
  open NineDecomposables public
module Hopf where
  open TenImage public
module Eighth where
  open Epsilon public
