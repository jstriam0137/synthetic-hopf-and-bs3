{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisMarkedChart where

-- Complete axial common drawing compared with the original opaque cap chart and all its exact marks.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (isSetBool)
open import Cubical.Data.Sum using (inl)
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.Physical.ColoredDrawingComparison as Compare
import SyntheticGeometry.BS3.Physical.MarkedCalculation as Result
import SyntheticGeometry.BS3.Physical.SplitCapRadii as Choice
import SyntheticGeometry.BS3.Octahedral.AxisSortedDrawing as S
import SyntheticGeometry.BS3.Octahedral.AxisMeridians as M
import SyntheticGeometry.BS3.Octahedral.AxisRimMarks as R
import SyntheticGeometry.BS3.Octahedral.AxisPolar as P
import SyntheticGeometry.BS3.Octahedral.AxisEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.ObservedFlagDrawing as Drawing
import SyntheticGeometry.BS3.Octahedral.ObservedFlagData as Data
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (poles-locally)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.FlagGraphGroupoid using (plain-graph-is-groupoid)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Sorted = S.Marked U i d using (vertex-set; centers)
  module Color = S.Marked.Color U i d using (color; edge-compatible; chamber-meets-cap)
  module Carrier = Drawing.Marked.Carrier U i d using (axial-permitted)
  module Common = Drawing.Marked U i d using (normal-color)
  module Meridian = M.Marked U i d using (chart; rim; unit-meridian)
  module Rim = R.Marked U i d using (zero; tail; marks)
  module Cap = P.Coordinates U i using (equivalence; disks; chart-readback)
  module Endpoint = Read.Coordinates U i using (equatorial; equatorial-computes)
  module Assembly = Compare.Chart.Colored.Along.At.Post.Disks.Points.Retained
    (two-set (signs-locally U i)) (two-discrete (signs-locally U i))
    (F.Signed.presentation (Axes U) (Signs U)) Sorted.vertex-set
    Color.color Color.edge-compatible Color.chamber-meets-cap
    isSetBool (two-set (signs-locally U i)) (two-set (poles-locally U d))
    (plain-graph-is-groupoid U) (Data.Marked.actual U i d)
    Choice.axial inl Carrier.axial-permitted Sorted.centers
    Meridian.chart (λ _ → refl) Meridian.rim Meridian.unit-meridian (P.Coordinates.disks U i)
    Rim.zero inl Common.normal-color Rim.tail Rim.marks
    (Cap.equivalence .fst) Cap.chart-readback
    (λ b → Endpoint.equatorial (Rim.zero b)) (λ b → Endpoint.equatorial-computes (Rim.zero b))
    using (retained-calculation)
  open Result.Calculation Assembly.retained-calculation public using (old; comparison) renaming (final to exact)
