{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonNormalReading where

-- Both actual diagonal normal readings use the retained raw subdivision
-- route and the original inverse compression, with exact finite colors.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as Relabel
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.NormalCornerReading as Reading
import SyntheticGeometry.BS3.Octahedral.HexagonCodeReadings as C
import SyntheticGeometry.BS3.Octahedral.HexagonSharedCode as S
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as H
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as E
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as N
import SyntheticGeometry.BS3.Octahedral.FlagSquareColors as Colors
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Read = C.Marked U i d using (node; inverse-image; code-inverse)
  module Shared = S.Marked U i d using (read; code; on-labels; module Rest; module FanChart)
  module Raw = E.Coordinates.Model U d using (Corner; Node)
  module Normal = N.Marked U i d using (sides)
  module Chart = H.Marked U i d using (corner-color; corner-color-readback; physical-bit)
  module Bit = H.Marked.PhysicalBit U i d using (read-normal)
  module Corner = Reading.Corner (Axes U) (Signs U) i (shape-discrete (torsor-shape U)) Chart.physical-bit
    using (at-axis)
  corner : Bool → Raw.Corner
  corner b = (i , Normal.sides .fst (inl b)) , Colors.Marked.mixed-side U i d b
  raw-normal : Bool → Raw.Node
  raw-normal b = inl (corner b)
  zero : Bool → Relabel.Vertices Shared.Rest.colored-diagram
  zero b = Read.node (raw-normal b)
  color-reading : (b : Bool) → Chart.corner-color (corner b) ≡ inl b
  color-reading b = Chart.corner-color-readback (corner b)
    ∙ Corner.at-axis (Normal.sides .fst (inl b)) ∙ cong inl (Bit.read-normal b)
  tag : (b : Bool) → Shared.code (zero b) .fst ≡ inl b
  tag b = Shared.on-labels (raw-normal b) ∙ color-reading b
  normal-image : (b : Bool) → Shared.read (G.vertex (zero b)) ≡ J.inl b
  normal-image b = Read.inverse-image (raw-normal b) ∙ cong Fan.Coordinates.ray (color-reading b)
  abstract
    code-normal : (b : Bool)
      → Shared.code (zero b) .snd ∙ cong Fan.Coordinates.ray (tag b) ≡ normal-image b
    code-normal b = Reading.append Fan.Coordinates.ray (Shared.code (zero b) .snd)
      (Shared.on-labels (raw-normal b)) (color-reading b) (Read.inverse-image (raw-normal b))
      (Read.code-inverse (raw-normal b))
