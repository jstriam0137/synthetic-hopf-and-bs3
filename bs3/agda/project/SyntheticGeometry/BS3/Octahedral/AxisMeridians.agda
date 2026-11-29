{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisMeridians where

-- The exact common-drawing radius on the actual axial equator is the
-- meridian of the unchanged mixed angular chart, including its rim.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.HITs.Join as Jn
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)
import SyntheticGeometry.BS3.Octahedral.SquareSharedCode as Code
import SyntheticGeometry.BS3.Octahedral.SquareSpokeGraph as Spokes
import SyntheticGeometry.BS3.Octahedral.AxisSortedDrawing as SortedCore
import SyntheticGeometry.BS3.Octahedral.ObservedFlagDrawing as Common
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.AngularConeLabels as Labels
import SyntheticGeometry.BS3.Physical.CodedAngularCharts as M
import SyntheticGeometry.BS3.Physical.MixedAngularCharts as Mixed

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Shared = Code.Marked U i d using (read; code; module Rest)
  module Spoke = Spokes.Marked U i d using (adjacency; normalizes; at-node; actual; angular)
  module Sorted = SortedCore.Marked U i d using (allowed; equatorial; equatorial-readback; transfers; module Sorted)
  module Actual = Sorted.Sorted using (physical; module EquatorCodes; module Observation)
  module Chart = Mixed.Axis {A = Signs U i} (orientation-at-vertex U d i) Shared.read
    using (chart; rim; axial; rim-normal; rim-transverse; include)
  module Label = Labels.Axial {N = Bool} isSetBool
    (two-set (signs-locally U i)) (two-set (poles-locally U d)) (orientation-at-vertex U d i .fst) using (code)
  angular-label : (v : Bool ⊎ Signs U i) → Spoke.angular v ≡ Label.code v
  angular-label (inl b) = refl
  angular-label (inr s) = refl
  module Exact = M.Axial.Reading Shared.Rest.colored-diagram
    (two-set (signs-locally U i)) (two-set (poles-locally U d)) (two-set (signs-locally U i))
    (orientation-at-vertex U d i) (Common.Marked.inner-is-groupoid U i d)
    Actual.EquatorCodes.colors Actual.EquatorCodes.near (λ s v → Sorted.allowed s (inl v))
    Shared.read Shared.code Spoke.adjacency Actual.physical Spoke.normalizes Spoke.at-node
    (λ v → sym (Spoke.actual v) ∙ angular-label (Shared.code v .fst)) using (chart; rim; rim-readback; at-node; normal-tail; canonical-tail; normal-tail-readback; normal-mark; module Radius)
  module Radius = Exact.Radius Sorted.equatorial Sorted.equatorial-readback using (comparison; unit-comparison)
  open Exact public using (chart; rim; rim-readback; at-node; normal-tail; canonical-tail; normal-tail-readback; normal-mark)
  open Radius public renaming (comparison to meridian; unit-comparison to unit-meridian)
