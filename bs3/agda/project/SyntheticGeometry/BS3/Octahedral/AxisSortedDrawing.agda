{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisSortedDrawing where

-- Actual axial cap assignment for the retained common drawing.  The
-- chosen chamber pole and every allowed radial vertex are derived from
-- the literal axial coloring.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (Discrete→isSet)
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.ColoredCaps as C
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.FlagGraphGroupoid using (plain-graph-is-groupoid)
import SyntheticGeometry.BS3.Octahedral.AxisColor as A
import SyntheticGeometry.BS3.Octahedral.ObservedFlagData as DataCore
import SyntheticGeometry.BS3.Octahedral.ObservedFlagDrawing as Drawing
import SyntheticGeometry.BS3.Physical.SortedDrawings as SD
import SyntheticGeometry.BS3.Physical.SplitCapRadii as Choice

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Flag = F.Signed (Axes U) (Signs U) using (presentation; Triangles)
  vertex-set = vertices-set (Discrete→isSet (shape-discrete (torsor-shape U)))
    (λ j → two-set (signs-locally U j))
  module Color = A.Coloring (Axes U) (Signs U) (shape-discrete (torsor-shape U)) i
    using (color; edge-compatible; chamber-meets-cap)
  module Order = C.Sorted (two-set (signs-locally U i)) Flag.presentation vertex-set
    Color.color Color.edge-compatible Color.chamber-meets-cap using (face-label; choice)
  module Data = DataCore.Marked U i d using (actual)
  module Carrier = Drawing.Marked.Carrier U i d using (which-axis; axial-apex; axial-permitted)
  centers : (t : Flag.Triangles)
    → Path (Signs U i ⊎ Poles U d) (inl (Carrier.which-axis t)) (inl (Order.face-label t))
  centers t = cong inl (sym (C.same-side (Order.face-label t) (Carrier.which-axis t)
    (subst (C.fits (inl (Order.face-label t))) (Carrier.axial-apex t) (Order.choice t .snd .snd .snd))))
  module Sorted = SD.Sorted.Colored.Along
    (two-set (signs-locally U i)) Flag.presentation vertex-set
    Color.color Color.edge-compatible Color.chamber-meets-cap
    isSetBool (two-set (signs-locally U i)) (two-set (poles-locally U d))
    (plain-graph-is-groupoid U) Data.actual
    using (pulled; sorted-groupoid; physical; physical-point; physical-point-computes; physical-node; module Fields; module EquatorCodes; module Natural; module Observation; module AtPoints)
  module Fill = SD.Sorted.Colored.Along.At
    (two-set (signs-locally U i)) Flag.presentation vertex-set
    Color.color Color.edge-compatible Color.chamber-meets-cap
    isSetBool (two-set (signs-locally U i)) (two-set (poles-locally U d))
    (plain-graph-is-groupoid U) Data.actual
    Choice.axial inl Carrier.axial-permitted centers
    using (allowed; center-path; observed; comparison; at-vertex; marked; radial; equatorial; equatorial-readback; transfers;
      module Native)
  open Fill public using (allowed; center-path; observed; comparison; at-vertex; marked; radial; equatorial; equatorial-readback; transfers;
    module Native)
