{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalCircle where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (Discrete; Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
import SyntheticGeometry.BS3.Octahedral.DiagonalHexagon as H
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as E
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as P
open import SyntheticGeometry.BS3.Octahedral.CoordinatedShapeInduction
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation

CircleProperty : (A Side : Type) (L : A → Type) → ((j : A) → L j ≃ Side) → Type
CircleProperty A Side L k = PT.∥ M.Model.Polygon A Side L (λ j → fst (k j)) ≃ Circle.S¹ ∥₁
module Normalize = Coordinated CircleProperty PT.∣ H.actual-hexagon-circle ∣₁
mixed-circles : {A Side : Type} (L : A → Type) (k : (j : A) → L j ≃ Side)
  → PT.∥ A ≃ S.Axis ∥₁ → PT.∥ Side ≃ Bool ∥₁ → CircleProperty A Side L k
mixed-circles = Normalize.merely (λ _ _ _ _ → PT.squash₁)

module RawRecognition (A Side : Type) (L : A → Type)
  (fi : Counted A) (inh : PT.∥ A ∥₁)
  (fo : (m : A) → Counted (S.OtherAxis A m))
  (io : (m : A) → PT.∥ S.OtherAxis A m ∥₁)
  (decide : Discrete Side) (side-of : (j : A) → L j → Side)
  (set-Side : isSet Side) (set-vertices : isSet (S.Incidence.Vertex A L)) where
  module Subdivision = E.Compare A Side L fi inh fo io decide side-of set-Side set-vertices
  module Mixed = M.Compare A Side L fi inh fo io decide side-of
  abstract
    recognize : PT.∥ M.Model.Polygon A Side L side-of ≃ Circle.S¹ ∥₁
      → PT.∥ Subdivision.Restriction.Caps.Equator ≃ Circle.S¹ ∥₁
    recognize = PT.map (λ e → compEquiv (invEquiv Subdivision.subdivision)
      (compEquiv Mixed.equivalence e))

abstract
  equator-circles : {A Side : Type} (L : A → Type) (k : (j : A) → L j ≃ Side)
    (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁)
    → PT.∥ P.Chart.Equator A Side L k shapes sides ≃ Circle.S¹ ∥₁
  equator-circles {A} {Side} L k shapes sides =
    RawRecognition.recognize A Side L (axes-counted shapes) (shape-inhabited shapes)
      (others-counted shapes) (others-inhabited shapes) (two-discrete sides) (λ j → fst (k j))
      (two-set sides) (vertices-set (Discrete→isSet (shape-discrete shapes))
        (λ j → isOfHLevelRespectEquiv 2 (invEquiv (k j)) (two-set sides)))
      (mixed-circles L k shapes sides)

  diagonal-circles : (U : Base) (d : Diagonals U)
    → PT.∥ P.diagonal-equator U d ≃ Circle.S¹ ∥₁
  diagonal-circles U d = equator-circles (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d)
