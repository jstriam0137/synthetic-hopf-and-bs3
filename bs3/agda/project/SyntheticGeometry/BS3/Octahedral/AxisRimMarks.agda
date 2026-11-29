{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisRimMarks where

-- The retained axial rim carries both actual normal marks.  Its target
-- paths are the literal inverse normal-circle readings, postcomposed by
-- the unchanged mixed chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (inl)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.RimMarkAlgebra as Algebra
import SyntheticGeometry.BS3.Octahedral.AxisMeridians as M
import SyntheticGeometry.BS3.Octahedral.AxisSortedDrawing as S
import SyntheticGeometry.BS3.Octahedral.SquareNormalReading as N
import SyntheticGeometry.BS3.Octahedral.SquareSharedCode as C
import SyntheticGeometry.BS3.Octahedral.ObservedFlagDrawing as Drawing
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (ray)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Meridian = M.Marked U i d
    using (chart; rim; normal-tail; canonical-tail; normal-tail-readback; normal-mark)
  module Normal = N.Marked U i d using (zero; small; normal-image; code-normal)
  module Shared = C.Marked U i d using (on-labels)
  module Physical = S.Marked.Sorted U i d using (physical-point; physical-point-computes; physical-node)
  module Common = Drawing.Marked U i d using (normal-color; at-normal)
  zero = Normal.zero
  tail : (b : Bool) → Meridian.chart (Jn.inr (G.vertex (zero b))) ≡ Jn.inl b
  tail b = Meridian.canonical-tail (G.vertex (zero b)) b (Normal.normal-image b)
  abstract
    marks : (b : Bool) → Meridian.rim (G.vertex (zero b)) ∙ tail b ≡ Common.at-normal b
    marks b = Algebra.finish (Meridian.rim (G.vertex (zero b))) (tail b)
      (Meridian.normal-tail (G.vertex (zero b)) b (Normal.normal-image b))
      (Physical.physical-point (zero b)) (Common.at-normal b)
      (Meridian.normal-tail-readback (G.vertex (zero b)) b (Normal.normal-image b))
      (Meridian.normal-mark (zero b) b (Shared.on-labels (Normal.small b))
        (Normal.normal-image b) (sym (Normal.code-normal b))
        (Physical.physical-point (zero b)) (Common.normal-color b) (Physical.physical-node (zero b)))
      (Physical.physical-point-computes (zero b))
