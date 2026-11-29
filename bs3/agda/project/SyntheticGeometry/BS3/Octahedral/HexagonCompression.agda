{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.HexagonCompression where

-- The actual flagged diagonal equator, with the full literal incidence
-- compression as inverse.  Its isEquiv producer is the finite six-normal
-- calculation, transported over the actual torsor's coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (isSetUnit)
open import Cubical.Functions.Embedding using (isEmbedding→Inj)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as E
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as D
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as N
import SyntheticGeometry.BS3.Octahedral.FlagSquareColors as Colors
import SyntheticGeometry.BS3.Polar.RawHexagonCompression as Raw
import SyntheticGeometry.BS3.Polar.NormalBitComparison as NB
import SyntheticGeometry.BS3.Physical.NormalBits as Bits
import SyntheticGeometry.BS3.Physical.HexagonSectorCriterion as Sector

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Model = E.Coordinates.Model U d using (Corner; Face; Dart; Polygon)
  module Normal = N.Marked U i d using (sides)
  normal : Model.Corner
  normal = (i , Normal.sides .fst (inl true)) , Colors.Marked.mixed-side U i d true

  module Coordinates = Raw.Construction (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
    using (raw-corner; raw-face)
  module Compression = Raw.Construction.At (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d) normal
    using (corner-color; corner-color-comparison; side-color; incidence; normal-bit; normal-bit-comparison; compress; equivalence; normal-readback; module Graph)
  open Coordinates public using (raw-corner; raw-face)
  open Compression public using (corner-color; side-color; incidence; normal-bit)

  module PhysicalBit = Bits.Coordinates (Axes U) (Signs U) i (shape-discrete (torsor-shape U)) Normal.sides
    using (normal-bit; read-normal; normal-vertex)
  module BitProof = NB.Coordinates (Axes U) (Signs U) i (shape-discrete (torsor-shape U)) Normal.sides
    using (true-complete)
  physical-bit : S.Incidence.Vertex (Axes U) (Signs U) → Bool
  physical-bit = PhysicalBit.normal-bit

  private
    only-normal : (c : Model.Corner) → physical-bit (inr (inl (c .fst))) ≡ true → c ≡ normal
    only-normal c p = Σ≡Prop (λ _ → Sum.isSet⊎ (two-set (poles-locally U d)) isSetUnit _ _)
      (isEmbedding→Inj Sum.isEmbedding-inl _ _
        (isEmbedding→Inj Sum.isEmbedding-inr _ _ (BitProof.true-complete (inr (inl (c .fst))) p)))

  normal-bit-readback : (c : Model.Corner) → normal-bit c ≡ physical-bit (inr (inl (c .fst)))
  normal-bit-readback = Compression.normal-bit-comparison
    (λ c → physical-bit (inr (inl (c .fst)))) (PhysicalBit.read-normal true) only-normal

  corner-color-readback : (c : Model.Corner) → corner-color c
    ≡ Sector.Coordinates.corner-color (Axes U) (Signs U) i
      (shape-discrete (torsor-shape U)) physical-bit (c .fst)
  corner-color-readback = Compression.corner-color-comparison physical-bit normal-bit-readback

  on-graph : Model.Polygon → J.join Bool (Signs U i)
  on-graph = Compression.compress

  subdivision : Model.Polygon ≃ D.diagonal-equator U d
  subdivision = E.diagonal-subdivision U d

  flagged-equator : J.join Bool (Signs U i) ≃ D.diagonal-equator U d
  flagged-equator = compEquiv (invEquiv Compression.equivalence) subdivision

  on-equator : D.diagonal-equator U d → J.join Bool (Signs U i)
  on-equator x = on-graph (invEq subdivision x)

  left-inverse : (x : J.join Bool (Signs U i)) → on-equator (flagged-equator .fst x) ≡ x
  left-inverse x = cong on-graph (retEq subdivision (invEq Compression.equivalence x))
    ∙ secEq Compression.equivalence x

  inverse-chart : (x : D.diagonal-equator U d) → invEq flagged-equator x ≡ on-equator x
  inverse-chart x = sym (left-inverse (invEq flagged-equator x))
    ∙ cong on-equator (secEq flagged-equator x)

  inverse-subdivision : (x : Model.Polygon) → invEq flagged-equator (subdivision .fst x) ≡ on-graph x
  inverse-subdivision x = inverse-chart (subdivision .fst x) ∙ cong on-graph (retEq subdivision x)

  positive-normal : flagged-equator .fst (J.inl true) ≡ subdivision .fst (G.vertex (inl normal))
  positive-normal = cong (subdivision .fst)
    (cong (invEq Compression.equivalence) (sym Compression.normal-readback)
      ∙ retEq Compression.equivalence (G.vertex (inl normal)))
