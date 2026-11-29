{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.CohomologicalContraction where

-- The contraction of the literal geometric outer pushout.  All four
-- cohomology tests, simple connectivity and finite dimension are
-- produced.  The small representative is explicit, so the coefficient
-- universe is genuinely Type₀ and no resizing principle is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected)
import SyntheticGeometry.Cellular.CohomologyContraction as CC
import SyntheticGeometry.BS3.SmallOrbit as Small
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as R
import SyntheticGeometry.BS3.Octahedral.AxisPolarChart as AxisChart
import SyntheticGeometry.BS3.Octahedral.AxialSimpleConnectivity as Simple
import SyntheticGeometry.BS3.Octahedral.MarkedDimension as Dimension
import SyntheticGeometry.BS3.LowerGeometry.AxialSignMap as Axis
import SyntheticGeometry.BS3.LowerGeometry.ActualDiagramCoordinates as Diagram
import SyntheticGeometry.BS3.LowerGeometry.ClosedLowerTests as Lower
import SyntheticGeometry.Octahedral.ClosedTopTests as Top
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)

module Maps (diagonal : F.Marks.DiagonalFrames → Plane)
  (agreement : (j : F.Marks.Flags)
    → Axis.plane-map (F.Marks.flag-axis j) ≡ diagonal (F.Marks.flag-diagonal j)) where

  plane-map : F.Marks.OrbitOverlap → Plane
  plane-map = Diagram.Maps.plane-map diagonal agreement
  Total : Type₁
  Total = P.Pushout plane-map F.Marks.forget-marks

  private
    module SimpleTotal = Simple.FromCharts.Compatible AxisChart.axis-polar-chart
      AxisChart.Marked.pole-labels diagonal agreement using (project; geometric-simply-connected)
    module SmallTotal = Small.Diagram plane-map using (SmallTotal; total)

    project-comparison : (x : F.Marks.OrbitOverlap) → SimpleTotal.project x ≡ plane-map x
    project-comparison (P.inl ((U , t) , i)) = refl
    project-comparison (P.inr d) = refl
    project-comparison (P.push ((U , t) , i , d) k) = refl

  simply-connected : isConnected 3 Total
  simply-connected = subst (λ l → isConnected 3 (P.Pushout l F.Marks.forget-marks))
    (funExt project-comparison) SimpleTotal.geometric-simply-connected

  module Based (t : F.FramesAt R.origin) where
    private
      module L = Lower.Maps.Based diagonal agreement t using (flag; base; module Coefficients)
      module Tests = L.Coefficients ℓ-zero using (second; third)
      module High = Top.Diagram ℓ-zero plane-map L.flag using (fourth; fifth)
      module Vanish = CC.PushoutTests plane-map F.Marks.forget-marks L.base
        using (space; vanishing-on-pushout)
      module Transfer = CC.SmallRepresentative Vanish.space SmallTotal.SmallTotal SmallTotal.total
        using (contraction)

    contractible : isContr Total
    contractible = Transfer.contraction (Dimension.outer-dimension plane-map) simply-connected
      (Vanish.vanishing-on-pushout 2 Tests.second)
      (Vanish.vanishing-on-pushout 3 Tests.third)
      (Vanish.vanishing-on-pushout 4 High.fourth)
      (Vanish.vanishing-on-pushout 5 High.fifth)

  abstract
    contractible : isContr Total
    contractible = PT.rec isPropIsContr Based.contractible
      (Tr.rec (isProp→isSet PT.squash₁) PT.∣_∣₁ (F.frames-at-connected R.origin .fst))
