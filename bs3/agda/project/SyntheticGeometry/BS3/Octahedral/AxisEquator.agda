{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.AxisEquator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.EquatorView as E
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates

module Chart (A : Type) (L : A → Type) (i : A)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module Raw = Cells.Raw A L i (shape-discrete shapes)
  module Original where
    Equator : Type
    Equator = AP.Chart.Equator A L i shapes signs
  module Restriction = E.View (two-set (signs i)) (F.Signed.presentation A L)
    (vertices-set (Discrete→isSet (shape-discrete shapes)) (λ j → two-set (signs j)))
    Raw.Color.color Raw.Color.edge-compatible Raw.Color.chamber-meets-cap

  diagram : R.Diagram ℓ-zero
  R.Vertices diagram = Raw.Node
  R.Edges diagram = Raw.Dart
  R.source diagram = Raw.source
  R.target diagram = Raw.target

  abstract
    node-is-equiv : isEquiv Raw.node
    node-is-equiv = fst (Cells.cells L shapes signs i (shape-discrete shapes))
    dart-is-equiv : isEquiv Raw.dart
    dart-is-equiv = snd (Cells.cells L shapes signs i (shape-discrete shapes))
  node-equivalence : Raw.Node ≃ Raw.ZeroNodes
  node-equivalence = Raw.node , node-is-equiv
  dart-equivalence : Raw.Dart ≃ Raw.ZeroEdges
  dart-equivalence = Raw.dart , dart-is-equiv

  module Relabel = R.Relabel diagram Restriction.raw-diagram node-equivalence dart-equivalence
    (λ d → Σ≡Prop (λ v → Restriction.color-set (Raw.Color.color v) (inr tt)) refl)
    (λ d → Σ≡Prop (λ v → Restriction.color-set (Raw.Color.color v) (inr tt)) refl)

  subdivision : Raw.Polygon ≃ Original.Equator
  subdivision = compEquiv Relabel.equivalence Restriction.equivalence

  subdivision-vertex : (v : Raw.Node)
    → fst subdivision (G.vertex v) ≡ G.vertex (Raw.node v)
  subdivision-vertex v = cong (fst Restriction.equivalence) (Relabel.vertex-beta v)
    ∙ Restriction.vertex-beta (Raw.node v)

module Coordinates (U : Base) (i : Axes U) =
  Chart (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)

axis-subdivision : (U : Base) (i : Axes U)
  → Cells.Model.Polygon (Axes U) (Signs U) i ≃ AP.axis-equator U i
axis-subdivision U i = Coordinates.subdivision U i
