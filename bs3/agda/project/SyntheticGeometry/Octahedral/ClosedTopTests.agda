{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.Octahedral.ClosedTopTests where

-- The actual native diagonal extension closes the only lower-degree
-- parameter of the fourth-degree top test.
open import Cubical.Foundations.Prelude
import SyntheticGeometry.Octahedral.TopTests as Top
import SyntheticGeometry.Cellular.CohomologyContraction as CC
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.LowerGeometry.ActualDiagonalExtension as Lower
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)

module Diagram (ℓC : Level) (l : F.Marks.OrbitOverlap → Plane) (j : F.Marks.Flags) where
  private
    module T = Top.Diagram ℓC l j using (base; null-third; fifth; module Fourth)
    module Fourth = T.Fourth (Lower.diagonal-second ℓC) using (fourth)
  open T public using (base; null-third; fifth)
  fourth : CC.PushoutTests.Test l F.Marks.forget-marks base ℓC 4
  fourth = Fourth.fourth
