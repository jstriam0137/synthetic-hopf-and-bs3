{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17EightRealized where

import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17EightSphereBoundaries as Rows
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.EightRealizationAtCofiber as Eight

module At (r : Five.At.Stage.R.RealizationData 59) where
  private
    module G = Five.At.Stage.R.Chosen 59 r using (module S)
    module R = Rows.At r using (boundary; restricts)
  module E = Eight.At.On G.S.projection R.boundary using (Realization; realize)
  abstract
    exists : PT.∥ E.Realization ∥₁
    exists = E.realize R.restricts
