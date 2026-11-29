{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalSortedDrawing where

-- Actual diagonal cap assignment for the very same common drawing.
-- Its chamber pole is read at the chamber's original corner.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (Discrete→isSet)
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.ColoredCaps as C
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally; side-at)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.FlagGraphGroupoid using (plain-graph-is-groupoid)
import SyntheticGeometry.BS3.Octahedral.DiagonalColor as DG
import SyntheticGeometry.BS3.Octahedral.ObservedFlagData as DataCore
import SyntheticGeometry.BS3.Octahedral.ObservedFlagDrawing as Drawing
import SyntheticGeometry.BS3.Physical.SortedDrawings as SD
import SyntheticGeometry.BS3.Physical.SplitCapRadii as Choice

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Flag = F.Signed (Axes U) (Signs U) using (presentation; Triangles)
  vertex-set = vertices-set (Discrete→isSet (shape-discrete (torsor-shape U)))
    (λ j → isOfHLevelRespectEquiv 2 (invEquiv (orientation-at-vertex U d j)) (two-set (poles-locally U d)))
  module Color = DG.Coloring (Axes U) (Signs U) (Poles U d)
    (axes-counted (torsor-shape U)) (shape-inhabited (torsor-shape U))
    (others-counted (torsor-shape U)) (others-inhabited (torsor-shape U))
    (two-discrete (poles-locally U d)) (side-at U d)
    using (color; edge-compatible; chamber-meets-cap)
  module Order = C.Sorted (two-set (poles-locally U d)) Flag.presentation vertex-set
    Color.color Color.edge-compatible Color.chamber-meets-cap using (face-label; choice)
  module Data = DataCore.Marked U i d using (actual)
  module Carrier = Drawing.Marked.Carrier U i d using (which-diagonal; diagonal-apex; diagonal-permitted)
  centers : (t : Flag.Triangles)
    → Path (Signs U i ⊎ Poles U d) (inr (Carrier.which-diagonal t)) (inr (Order.face-label t))
  centers t = cong inr (sym (C.same-side (Order.face-label t) (Carrier.which-diagonal t)
    (subst (C.fits (inl (Order.face-label t))) (Carrier.diagonal-apex t) (Order.choice t .snd .fst))))
  module Sorted = SD.Sorted.Colored.Along
    (two-set (poles-locally U d)) Flag.presentation vertex-set
    Color.color Color.edge-compatible Color.chamber-meets-cap
    isSetBool (two-set (signs-locally U i)) (two-set (poles-locally U d))
    (plain-graph-is-groupoid U) Data.actual
    using (pulled; sorted-groupoid; physical; physical-point; physical-point-computes; physical-node; module Fields; module EquatorCodes; module Natural; module Observation; module AtPoints)
  module Fill = SD.Sorted.Colored.Along.At
    (two-set (poles-locally U d)) Flag.presentation vertex-set
    Color.color Color.edge-compatible Color.chamber-meets-cap
    isSetBool (two-set (signs-locally U i)) (two-set (poles-locally U d))
    (plain-graph-is-groupoid U) Data.actual
    Choice.diagonal inr Carrier.diagonal-permitted centers
    using (allowed; center-path; observed; comparison; at-vertex; marked; radial; equatorial; equatorial-readback; transfers;
      module Native)
  open Fill public using (allowed; center-path; observed; comparison; at-vertex; marked; radial; equatorial; equatorial-readback; transfers;
    module Native)
