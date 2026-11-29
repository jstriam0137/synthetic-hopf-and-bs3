{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisPolygonOrientation where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; notnot; if_then_else_; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (isProp¬)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Cellular.DirectedIncidence as DI
import SyntheticGeometry.BS3.Cellular.PolygonWalk as Walk
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
import SyntheticGeometry.BS3.Octahedral.PolygonOrientationFinite as F
import SyntheticGeometry.BS3.Octahedral.OtherAxes as Other
open import SyntheticGeometry.BS3.Octahedral.SignCoordinates
open import SyntheticGeometry.BS3.Octahedral.Action using (Vertex; antipode)
open import SyntheticGeometry.BS3.Octahedral.Rotations using (positive-frame)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (others-inhabited)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

bool-sections : {ℓ : Level} (B : Bool → Type ℓ) → ((b : Bool) → B b) ≃ (B false × B true)
bool-sections B = isoToEquiv (iso (λ f → f false , f true)
  (λ { (x , y) false → x ; (x , y) true → y }) (λ _ → refl)
  (λ f → funExt λ { false → refl ; true → refl }))

import SyntheticGeometry.BS3.Octahedral.AxisOrientationBits as Bits

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open Bits.Marked U i s public

  module Precompose = Walk.DependentEquivalence L
  side-chart : (j : Others) → Side ≃ (L j × L (bar j))
  side-chart j = compEquiv (Precompose.precompose (Other.Marked.pair U i j))
    (bool-sections (λ b → L (fst (Other.Marked.pair U i j) b)))
  side-bit-chart : (j : Others) → Side ≃ (L j × Bool)
  side-bit-chart j = compEquiv (side-chart j) (Σ-cong-equiv-snd (third-bit-equiv j))

  abstract
    bit-swap : (u : Side) (j : Others) → flag-bit (u , bar j) ≡ not (flag-bit (u , j))
    bit-swap u j = cong (λ k → orientation (fst s) (fst (u (bar j))) (fst (u k)))
        (W.Marked.complement-squared U i j)
      ∙ PT.rec (isSetBool _ _) at (W.Facts.inhabited U)
      where
      at : (t : T.carrier U)
        → orientation (fst s) (fst (u (bar j))) (fst (u j)) ≡ not (flag-bit (u , j))
      at t = sym (W.Marked.Frame.orientation-at U (fst s) (fst (u (bar j))) (fst (u j)) t)
        ∙ F.orientation-swapped (fst (fst s) t) (fst (fst (u j)) t) (fst (fst (u (bar j))) t)
        ∙ cong (λ q → if q then not (positive-frame (fst (fst s) t)
              (fst (fst (u j)) t) (fst (fst (u (bar j))) t)) else false)
          (frame-distinct t j (u j) (u (bar j)))
        ∙ cong not (W.Marked.Frame.orientation-at U (fst s) (fst (u j)) (fst (u (bar j))) t)

    bit-on-axes-is-equiv : (u : Side) → isEquiv (λ j → flag-bit (u , j))
    bit-on-axes-is-equiv u = PT.rec (isPropIsEquiv (λ j → flag-bit (u , j))) at
      (others-inhabited (torsor-shape U) i)
      where
      at : (j : Others) → isEquiv (λ j → flag-bit (u , j))
      at j = rCancelIsEquiv (λ k → flag-bit (u , k)) (fst pair)
        (F.bit-equiv phase flip) (snd pair)
        where
        pair : Bool ≃ Others
        pair = Other.Marked.pair U i j
        phase : Bool → Bool
        phase b = flag-bit (u , fst pair b)
        flip : (b : Bool) → phase (not b) ≡ not (phase b)
        flip false = bit-swap u j
        flip true = sym (notnot (flag-bit (u , j))) ∙ cong not (sym (bit-swap u j))

  bit-on-axes : (u : Side) → Others ≃ Bool
  bit-on-axes u = (λ j → flag-bit (u , j)) , bit-on-axes-is-equiv u

  corner-map : Dart → Corner × Bool
  corner-map d = corner-of d , flag-bit d
  corner-inverse : Corner × Bool → Dart
  corner-inverse ((j , a) , b) = invEq (side-bit-chart j) (a , b) , j
  corner-section : (x : Corner × Bool) → corner-map (corner-inverse x) ≡ x
  corner-section ((j , a) , b) = cong₂ _,_
    (cong (j ,_) (cong fst (secEq (side-bit-chart j) (a , b))))
    (cong snd (secEq (side-bit-chart j) (a , b)))
  corner-retraction : (d : Dart) → corner-inverse (corner-map d) ≡ d
  corner-retraction (u , j) = cong (_, j) (retEq (side-bit-chart j) u)

  side-map : Dart → Side × Bool
  side-map d = fst d , flag-bit d
  side-inverse : Side × Bool → Dart
  side-inverse (u , b) = u , invEq (bit-on-axes u) b
  side-section : (x : Side × Bool) → side-map (side-inverse x) ≡ x
  side-section (u , b) = cong (u ,_) (secEq (bit-on-axes u) b)
  side-retraction : (d : Dart) → side-inverse (side-map d) ≡ d
  side-retraction (u , j) = cong (u ,_) (retEq (bit-on-axes u) j)

  abstract
    corner-bit-is-equiv : isEquiv corner-map
    corner-bit-is-equiv = snd (isoToEquiv (iso corner-map corner-inverse corner-section corner-retraction))
    side-bit-is-equiv : isEquiv side-map
    side-bit-is-equiv = snd (isoToEquiv (iso side-map side-inverse side-section side-retraction))

  module Directed = DI.Oriented Corner Side Dart corner-of fst flag-bit corner-bit-is-equiv side-bit-is-equiv

  square-outgoing : Node ≃ Dart
  square-outgoing = Directed.outgoing-equiv
  square-directed : Walk.Walk.Polygon Node Directed.next ≃ Model.Polygon
  square-directed = Directed.directed-chart
  directed-equator : Walk.Walk.Polygon Node Directed.next ≃ AP.axis-equator U i
  directed-equator = compEquiv square-directed (E.axis-subdivision U i)
