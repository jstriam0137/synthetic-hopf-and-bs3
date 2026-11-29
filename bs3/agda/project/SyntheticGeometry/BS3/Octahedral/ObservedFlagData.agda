{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.ObservedFlagData where

-- The actual common drawing data, packaged without changing its maps.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Sigma
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)
import SyntheticGeometry.BS3.Octahedral.ObservedFlagDrawing as Drawing
import SyntheticGeometry.BS3.Physical.ObservedDrawingRelabel as D

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Existing = Drawing.Marked U i d using (axial; diagonal; module Carrier; module Edges)
  module Data = D.Colored Bool (Signs U i) (Poles U d) isSetBool
    (two-set (signs-locally U i)) (two-set (poles-locally U d)) using (Data; module Data; axial-drawing; diagonal-drawing)
  actual : Data.Data (F.Signed.presentation (Axes U) (Signs U))
  Data.Data.color actual = Existing.Carrier.axial-first
  Data.Data.adjacent actual = Existing.Edges.axial-adjacent
  Data.Data.normal actual = Existing.Carrier.which-normal
  Data.Data.axial actual = Existing.Carrier.which-axis
  Data.Data.diagonal actual = Existing.Carrier.which-diagonal
  Data.Data.bounded actual t k = Existing.Carrier.triangle-labels t k .fst
  axial-readback : (x : FlagFamily U) → Data.axial-drawing _ actual x ≡ Existing.axial x
  axial-readback x = refl
  diagonal-readback : (x : FlagFamily U) → Data.diagonal-drawing _ actual x ≡ Existing.diagonal x
  diagonal-readback x = refl
