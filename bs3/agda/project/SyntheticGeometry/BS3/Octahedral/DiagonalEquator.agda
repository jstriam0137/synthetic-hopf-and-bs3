{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalEquator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.EquatorView as E
import SyntheticGeometry.BS3.Octahedral.DiagonalColor as DC
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation

open import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorCells using (module Raw)

module Compare (A Side : Type) (L : A → Type)
  (fi : Counted A) (inh : PT.∥ A ∥₁)
  (fo : (m : A) → Counted (S.OtherAxis A m))
  (io : (m : A) → PT.∥ S.OtherAxis A m ∥₁)
  (decide : Discrete Side) (side-of : (j : A) → L j → Side)
  (set-Side : isSet Side) (set-vertices : isSet (S.Incidence.Vertex A L)) where
  module Model = Raw A Side L fi inh fo io decide side-of
  module Restriction = E.View set-Side (F.Signed.presentation A L)
    set-vertices Model.Color.color Model.Color.edge-compatible Model.Color.chamber-meets-cap

  abstract
    node-is-equiv : isEquiv Model.node
    node-is-equiv = snd Model.node-equivalence
    dart-is-equiv : isEquiv Model.dart
    dart-is-equiv = snd Model.dart-equivalence
  node-equivalence : Model.Node ≃ Model.ZeroNodes
  node-equivalence = Model.node , node-is-equiv
  dart-equivalence : Model.Dart ≃ Model.ZeroEdges
  dart-equivalence = Model.dart , dart-is-equiv
  module Relabel = R.Relabel Model.diagram Restriction.raw-diagram node-equivalence dart-equivalence
    (λ { ((f , m) , p , q) → refl }) (λ { ((f , m) , p , q) → refl })

  abstract
    subdivision : Model.Polygon ≃ Restriction.Caps.Equator
    subdivision = compEquiv Relabel.equivalence Restriction.equivalence

    subdivision-readback : (x : Model.Polygon)
      → subdivision .fst x ≡ Restriction.equivalence .fst (Relabel.equivalence .fst x)
    subdivision-readback x = refl

    subdivision-vertex : (v : Model.Node)
      → fst subdivision (G.vertex v) ≡ G.vertex (Model.node v)
    subdivision-vertex v = cong (fst Restriction.equivalence) (Relabel.vertex-beta v)
      ∙ Restriction.vertex-beta (Model.node v)

    subdivision-vertex-readback : (v : Model.Node)
      → subdivision-readback (G.vertex v)
          ∙ (cong (Restriction.equivalence .fst) (Relabel.vertex-beta v)
            ∙ Restriction.vertex-beta (Model.node v))
        ≡ subdivision-vertex v
    subdivision-vertex-readback v = sym (lUnit
      (cong (fst Restriction.equivalence) (Relabel.vertex-beta v) ∙ Restriction.vertex-beta (Model.node v)))

module Chart (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁) where
  module Original where
    Equator : Type
    Equator = DP.Chart.Equator A Side L k shapes sides
  module Comparison = Compare A Side L (axes-counted shapes) (shape-inhabited shapes)
    (others-counted shapes) (others-inhabited shapes) (two-discrete sides) (λ j → fst (k j))
    (two-set sides) (vertices-set (Discrete→isSet (shape-discrete shapes))
      (λ j → isOfHLevelRespectEquiv 2 (invEquiv (k j)) (two-set sides)))
  open Comparison public using (module Model; subdivision; subdivision-vertex; subdivision-readback; subdivision-vertex-readback)
