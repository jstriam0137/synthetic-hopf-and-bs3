{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalPolar where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Join
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.ClosedCapView as V
import SyntheticGeometry.BS3.Octahedral.DiagonalColor as DC
open import SyntheticGeometry.BS3.Octahedral.DiagonalDisks using (diagonal-disks)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation

module Chart (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁) where

  module Color = DC.Coloring A L Side (axes-counted shapes) (shape-inhabited shapes)
    (others-counted shapes) (others-inhabited shapes) (two-discrete sides) (λ j → fst (k j))
    using (color; edge-compatible; chamber-meets-cap; marked-center)
  module Closed = V.View (two-set sides) (two-discrete sides) (F.Signed.presentation A L)
    (vertices-set (Discrete→isSet (shape-discrete shapes))
      (λ j → isOfHLevelRespectEquiv 2 (invEquiv (k j)) (two-set sides)))
    Color.color Color.edge-compatible Color.chamber-meets-cap
    using (Equator; module Raw; full-cap-chart; full-cap-chart-pole)
  module Caps where
    Equator : Type
    Equator = Closed.Equator

  Equator : Type
  Equator = Caps.Equator

  abstract
    disks : (s : Side) → isContr (Closed.Raw.Realization s)
    disks = diagonal-disks L k shapes sides (axes-counted shapes) (shape-inhabited shapes)
      (others-counted shapes) (others-inhabited shapes) (two-discrete sides)
  
    equivalence : F.Signed.ConeRealization A L ≃ Join.join Side Equator
    equivalence = Closed.full-cap-chart disks

    chart-readback : (x : F.Signed.ConeRealization A L)
      → equivalence .fst x ≡ Closed.full-cap-chart disks .fst x
    chart-readback x = refl
  
    vertex : (s : Side) (v : S.Incidence.Vertex A L) → Color.color v ≡ inl s
      → fst equivalence (P.realization-vertex v) ≡ Join.inl s
    vertex = Closed.full-cap-chart-pole disks
  
    center : (s : Side)
      → fst equivalence (P.realization-vertex (inr (inr (λ j → invEq (k j) s)))) ≡ Join.inl s
    center s = vertex s (inr (inr (λ j → invEq (k j) s))) (Color.marked-center k (λ _ _ → refl) s)

module Coordinates (U : Base) (d : Diagonals U) =
  Chart (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d)

diagonal-equator : (U : Base) → Diagonals U → Type
diagonal-equator U d = Coordinates.Equator U d

diagonal-poles : (U : Base) (d : Diagonals U)
  → FlagFamily U ≃ Join.join (Poles U d) (diagonal-equator U d)
diagonal-poles U d = Coordinates.equivalence U d

diagonal-center : (U : Base) (d : Diagonals U) (s : Poles U d)
  → fst (diagonal-poles U d)
    (P.realization-vertex (inr (inr (λ j → invEq (orientation-at-vertex U d j) s)))) ≡ Join.inl s
diagonal-center U d = Coordinates.center U d
