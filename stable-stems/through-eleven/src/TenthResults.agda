{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthResults where

-- The 2-primary calculation and the criterion at 3.
-- The conditional classifications take an explicit nonvanishing proof.
open import TenthDetection public using
  (twelve; extra; obstruction; first-axis; second-axis; mu-eta; upper; module Whitehead; module Detected)
open import TenthCharts public
import TenthOddCriterion
import TenthAtTwo
import TenthCyclic
import TenthStem
import TenthMarks
import OctonionicSquare
import TodaSuspension
import BetaSeven
import OddTenth
import JamesAxisKernel
import JamesRelativeAxis
import JamesSphericalPair

module AtTwo where
  open TenthAtTwo public
module AtThree where
  open TenthOddCriterion public
  module Suspension where
    open OddTenth public
  module Toda where
    open BetaSeven public
  module Relative where
    open JamesRelativeAxis public
    module Kernel where
      open JamesAxisKernel public
    module Pairing where
      open JamesSphericalPair public
module Kernels where
  open TenthCyclic public
  module Eight = OctonionicSquare.Tenth.FullOrder extra
module Marks where
  open TenthMarks public
module Previous where
  open TenthStem public
