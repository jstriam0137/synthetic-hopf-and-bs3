{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonNormalCoordinates where

-- Both original normal vertices as actual consensus-graph labels,
-- together with the literal antipodal endpoint change.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; isSet⊎)
open import Cubical.Data.Unit using (isSetUnit)
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as E
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as H
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as N
import SyntheticGeometry.BS3.Octahedral.FlagSquareColors as Colors
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection as Reflection
import SyntheticGeometry.BS3.Polar.RawHexagonCompression as Raw
import SyntheticGeometry.BS3.Polar.MixedCompressionCoordinates as C
import SyntheticGeometry.BS3.Physical.NormalCoordinateReversal as Reversal
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-set)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Model = E.Coordinates.Model U d using (Node; Corner; ZeroNodes; node)
  module Labels = N.Marked U i d using (labels; transfer; sides)
  module Coordinates = C.Coordinates (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
    using (module Compare)
  module RawLabels = Raw.Construction (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
    using (corner-from; module Mixed)
  module Ref = Reflection.WithSigns (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (poles-locally U d) (signs-locally U)
    using (flip-corner)
  module Normal = Reversal.Coordinates (S.OtherAxis (Axes U) i) (Signs U i)
    (λ j → Signs U (j .fst)) (signs-locally U i) (λ j → signs-locally U (j .fst))
    Labels.labels Labels.transfer using (side-commutes)

  mixed-normal : RawLabels.Mixed.Corner
  mixed-normal = RawLabels.corner-from (H.Marked.normal U i d)
  mixed-negative : RawLabels.Mixed.Corner
  mixed-negative = Ref.flip-corner mixed-normal
  raw-node : Bool → Model.Node
  raw-node true = Coordinates.Compare.node-from (inl mixed-normal)
  raw-node false = inl ((i , Labels.sides .fst (inl false)) , Colors.Marked.mixed-side U i d false)
  raw-flipped : Model.Node
  raw-flipped = Coordinates.Compare.node-from (inl mixed-negative)
  zero : Bool → Model.ZeroNodes
  zero b = Model.node (raw-node b)
  zero-flipped : Model.ZeroNodes
  zero-flipped = Model.node raw-flipped
  abstract
    raw-end : raw-flipped ≡ raw-node false
    raw-end = cong inl (Σ≡Prop (λ _ → isSet⊎ (two-set (poles-locally U d)) isSetUnit _ _)
      (cong (i ,_) (Normal.side-commutes (inl true))))
  zero-end : zero-flipped ≡ zero false
  zero-end = cong Model.node raw-end

  canonical-raw : Bool → Model.Node
  canonical-raw b = inl ((i , Labels.sides .fst (inl b)) , Colors.Marked.mixed-side U i d b)
  canonical-zero : Bool → Model.ZeroNodes
  canonical-zero b = Model.node (canonical-raw b)
  abstract
    raw-start : raw-node true ≡ canonical-raw true
    raw-start = cong inl (Raw.Construction.corner-section (Axes U) (Poles U d) (Signs U)
      (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d) (H.Marked.normal U i d))
  zero-start : zero true ≡ canonical-zero true
  zero-start = cong Model.node raw-start
