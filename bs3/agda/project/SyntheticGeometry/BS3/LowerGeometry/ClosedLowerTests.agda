{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ClosedLowerTests where

-- The actual degree-two and degree-three orbit tests.  Every group
-- coordinate, comparison square, extension, class restriction and
-- third-degree nullity is produced from the retained marked geometry.
-- The only geometric argument is the whole agreement of its two
-- physical polar maps; no separate probes or algebraic certificates
-- are requested by this assembly.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import SyntheticGeometry.Cellular.CohomologyContraction as CC
import SyntheticGeometry.Cellular.LowerOrbit.SecondExactness as E
import SyntheticGeometry.BS3.Octahedral.LowerGroupCoordinates as Groups
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.OrbitConnectivity as Connected
import SyntheticGeometry.BS3.LowerGeometry.MarkedConnectivity as Marks
import SyntheticGeometry.BS3.LowerGeometry.MarkedSpinFrames as MarkedSpin
import SyntheticGeometry.BS3.LowerGeometry.ActualSpinFrames as Spin
import SyntheticGeometry.BS3.LowerGeometry.FrameSubgroups as Subgroups
import SyntheticGeometry.BS3.LowerGeometry.ActualDiagramCoordinates as Coordinates
import SyntheticGeometry.BS3.LowerGeometry.ActualDiagonalExtension as Diagonal
import SyntheticGeometry.BS3.LowerGeometry.AxialSignMap as Axis
import SyntheticGeometry.BS3.FiniteExtensions.GeometricSecondExactnessWithLeftClasses as Exact
import SyntheticGeometry.BS3.Polar.PlaneClasses as PlaneClasses
import SyntheticGeometry.Octahedral.ClosedTopTests as Top
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)

module Maps (diagonal : F.Marks.DiagonalFrames → Plane)
  (agreement : (j : F.Marks.Flags)
    → Axis.plane-map (F.Marks.flag-axis j) ≡ diagonal (F.Marks.flag-diagonal j)) where
  plane-map : F.Marks.OrbitOverlap → Plane
  plane-map = Coordinates.Maps.plane-map diagonal agreement

  module Based (t : F.FramesAt C.origin) where
    flag : F.Marks.Flags
    flag = Subgroups.Family.flag F.FramesAt t
    base : F.Marks.OrbitOverlap
    base = P.inl (F.Marks.flag-axis flag)

    private
      Chart : Type₁
      Chart = Coordinates.Maps.Based.Coordinates diagonal agreement t

    module Coefficients (ℓC : Level) where
      Test : ℕ → Type (ℓ-suc ℓC)
      Test n = CC.PushoutTests.Test plane-map F.Marks.forget-marks base ℓC n
      private
        test-prop : (n : ℕ) → isProp (Test n)
        test-prop n = isPropΠ λ A → isProp×
          (isPropΠ λ f → isPropΠ λ g → isPropΠ λ h → PT.squash₁)
          (isPropΠ λ z → isPropΠ λ k → PT.squash₁)

        module Chosen (chart : Chart) where
          open Groups.Geometry.Algebra.Coordinates F.Marks.flag-axis F.Marks.flag-diagonal
            flag plane-map F.Marks.forget-marks chart using (l-iso)
          module Second = Exact.Geometry {ℓC = ℓC} F.Marks.flag-axis F.Marks.flag-diagonal
            flag plane-map F.Marks.forget-marks
            Marks.flag-connected Marks.axis-connected Marks.diagonal-connected
            Connected.plane-connected F.frames-connected
            MarkedSpin.common-two-type-is-groupoid MarkedSpin.axis-two-type-is-groupoid
            MarkedSpin.diagonal-two-type-is-groupoid Spin.frames-two-type-is-groupoid
            chart Diagonal.extension using (exactness)

          exactness : (A : AbGroup ℓC)
            → E.Diagram.ExactAt F.Marks.flag-axis F.Marks.flag-diagonal
              plane-map F.Marks.forget-marks (EM∙ A 3)
          exactness = Second.exactness
            (PlaneClasses.At.classes (plane-map base) Connected.plane-connected l-iso)

          tests : Test 2 × Test 3
          tests = Groups.Geometry.lower-tests F.Marks.flag-axis F.Marks.flag-diagonal
            flag plane-map F.Marks.forget-marks base
            Marks.flag-connected Marks.axis-connected Marks.diagonal-connected
            Connected.plane-connected F.frames-connected chart Diagonal.extension exactness
            (Top.Diagram.null-third ℓC plane-map flag)

      abstract
        tests : Test 2 × Test 3
        tests = PT.rec (isProp× (test-prop 2) (test-prop 3)) Chosen.tests
          (Coordinates.Maps.Based.coordinates diagonal agreement t)
        second : Test 2
        second = tests .fst
        third : Test 3
        third = tests .snd
