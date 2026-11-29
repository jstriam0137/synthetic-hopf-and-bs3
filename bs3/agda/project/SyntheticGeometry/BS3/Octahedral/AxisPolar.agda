{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.AxisPolar where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
open import Cubical.Relation.Nullary using (Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Join
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.ClosedCapView as V
import SyntheticGeometry.BS3.Octahedral.AxisColor as AC
open import SyntheticGeometry.BS3.Octahedral.AxisDisks using (axis-disks)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates

module Chart (A : Type) (L : A → Type) (i : A)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where

  module Color = AC.Coloring A L (shape-discrete shapes) i
  module Closed = V.View (two-set (signs i)) (two-discrete (signs i)) (F.Signed.presentation A L)
    (vertices-set (Discrete→isSet (shape-discrete shapes)) (λ j → two-set (signs j)))
    Color.color Color.edge-compatible Color.chamber-meets-cap
    using (Equator; module Raw; full-cap-chart; full-cap-chart-pole)
  module Caps where
    Equator : Type
    Equator = Closed.Equator

  Equator : Type
  Equator = Caps.Equator

  abstract
    disks : (s : L i) → isContr (Closed.Raw.Realization s)
    disks = axis-disks L shapes signs i (shape-discrete shapes) (two-discrete (signs i))
  
    equivalence : F.Signed.ConeRealization A L ≃ Join.join (L i) Equator
    equivalence = Closed.full-cap-chart disks

    chart-readback : (x : F.Signed.ConeRealization A L)
      → equivalence .fst x ≡ Closed.full-cap-chart disks .fst x
    chart-readback x = refl
  
    vertex : (s : L i) (v : S.Incidence.Vertex A L) → Color.color v ≡ inl s
      → fst equivalence (P.realization-vertex v) ≡ Join.inl s
    vertex = Closed.full-cap-chart-pole disks
  
    corner : (s : L i) → fst equivalence (P.realization-vertex (inl (i , s))) ≡ Join.inl s
    corner s = vertex s (inl (i , s)) (Color.marked-corner s)

module Coordinates (U : Base) (i : Axes U) =
  Chart (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)

axis-equator : (U : Base) → Axes U → Type
axis-equator U i = Coordinates.Equator U i

coordinate-poles : (U : Base) (i : Axes U)
  → FlagFamily U ≃ Join.join (Signs U i) (axis-equator U i)
coordinate-poles U i = Coordinates.equivalence U i

coordinate-corner : (U : Base) (i : Axes U) (s : Signs U i)
  → fst (coordinate-poles U i) (P.realization-vertex (inl (i , s))) ≡ Join.inl s
coordinate-corner U i = Coordinates.corner U i
