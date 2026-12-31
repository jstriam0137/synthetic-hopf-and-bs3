{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySelectedRoot where

-- The sphere tower supplies the tests and the joint component.
-- Connectedness of the tower choices gives a selected half of
-- the marked element of order four in the twentieth stem.

open import Cubical.Foundations.Prelude using (_≡_)
open import StableTower using (T₁₂)
open import TwentySolution using (Solution; level; select; select-at; module Axis)
import NuStarDoubles
import ProbeBranchEvaluation
import ProbeClosedComponent
import ProbeRowAgreement
import ProbeFinalSelection

private
  module At (t : T₁₂) where
    module Initial = ProbeClosedComponent.Over t using (start; reach; chosen)
    module Evaluation = ProbeBranchEvaluation.Over t using (read; module At)

    -- The degree-64 test comes from the first doubling of the class
    -- detected by h₂h₄ in stem 18.
    module Choose = ProbeFinalSelection.Over.From.Evaluate t Initial.start
      {S = Solution} level Evaluation.read Evaluation.At.coherent Initial.reach
      (NuStarDoubles.Over.hit₃ t) (ProbeRowAgreement.Over.For.Given.agree t)
      using (chosen)

abstract
  over : T₁₂ → Solution
  over t = At.Choose.chosen t (At.Initial.chosen t)

  solution : Solution
  solution = select over

  agrees : (t : T₁₂) → solution ≡ over t
  agrees = select-at over

open Axis solution public using (generator; double; fourth; chart; realizes)
