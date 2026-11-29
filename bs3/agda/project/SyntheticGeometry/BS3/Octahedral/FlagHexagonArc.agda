{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagHexagonArc where

-- The retained six-step mixed halfwalk, read in the literal normal/sign
-- compression.  The circle detector is the previously proved full tour.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Functions.Embedding using (isEmbedding→Inj)
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.CircleCollapse as Collapse
import SyntheticGeometry.BS3.Cellular.PolygonWeights as W
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
import SyntheticGeometry.BS3.Polar.MixedCompression as C
import SyntheticGeometry.BS3.Polar.MixedCompressionEndpoint as Endpoint
import SyntheticGeometry.BS3.Polar.MixedCompressionEquivalence as Proof
import SyntheticGeometry.BS3.Polar.MarkedCompressionReading as Read
import SyntheticGeometry.BS3.Polar.RawHexagonCompression as Raw
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals; axes-set)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-discrete)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete; others-inhabited)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as HC
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection as R
import SyntheticGeometry.BS3.Octahedral.DiagonalTourData as TourSource
import SyntheticGeometry.BS3.Octahedral.DiagonalTourNegative as Negative
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as Turns
import SyntheticGeometry.BS3.Octahedral.FlagHexagonOrientation as Normal

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Model = M.Model (Axes U) (Poles U d) (Signs U) (λ j → orientation-at-vertex U d j .fst)
    using (Corner; Face; Dart; Polygon; corner; diagram)
  module RawLabels = Raw.Construction (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d) using (corner-from)
  normal : Model.Corner
  normal = RawLabels.corner-from (HC.Marked.normal U i d)
  module Reflection = R.WithSigns (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (poles-locally U d) (signs-locally U) using (flip-corner)
  negative : Model.Corner
  negative = Reflection.flip-corner normal
  corner-dec : Discrete Model.Corner
  corner-dec = Proof.corner-discrete (Signs U) (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
  axis-dec = shape-discrete (torsor-shape U)
  module Compression = C.Construction (Axes U) (Poles U d) (Signs U)
    (λ j → orientation-at-vertex U d j .fst) axis-dec corner-dec normal
    using (compress; corner-color; corner-at-normal)
  abstract
    compression-is-equiv : isEquiv Compression.compress
    compression-is-equiv = Proof.compression-is-equiv (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) axis-dec corner-dec normal
  compression : Model.Polygon ≃ J.join Bool (Signs U i)
  compression = Compression.compress , compression-is-equiv
  positive-color : Compression.corner-color normal ≡ inl true
  positive-color = Compression.corner-at-normal

  private
    fiber-path : {A : Type} {B : A → Type} (setA : isSet A) {a : A} {x y : B a}
      → Path (Σ A B) (a , x) (a , y) → x ≡ y
    fiber-path {B = B} setA {a} {x} {y} p = subst (λ q → PathP (λ t → B (q t)) x y)
      (setA a a (cong fst p) refl) (λ t → p t .snd)
    flip-apart : (n : Model.Corner) → ¬ (Reflection.flip-corner n ≡ n)
    flip-apart ((m , u) , mixed) h = PT.rec Empty.isProp⊥
      (λ j → Two.Swap.different (Signs U (j .fst)) (signs-locally U (j .fst)) (u j)
        (sym (cong (λ v → v j) (fiber-path (axes-set U) (cong fst h)))))
      (others-inhabited (torsor-shape U) m)
  abstract
    opposite-apart : ¬ (negative ≡ normal)
    opposite-apart = flip-apart normal
  negative-color : Compression.corner-color negative ≡ inl false
  negative-color = Endpoint.Construction.other-at-axis (Axes U) (Poles U d) (Signs U)
    (λ j → orientation-at-vertex U d j .fst) axis-dec corner-dec normal negative refl opposite-apart
  positive-end : Compression.compress (G.vertex (inl normal)) ≡ J.inl true
  positive-end = cong Fan.Coordinates.ray positive-color
  negative-end : Compression.compress (G.vertex (inl negative)) ≡ J.inl false
  negative-end = cong Fan.Coordinates.ray negative-color

  module Signed (s : Poles U d) where
    module Tour where
      flag-bit : Model.Dart → Bool
      flag-bit = TourSource.Marked.flag-bit U d s
      discrete-corner : Discrete Model.Corner
      discrete-corner = TourSource.Marked.discrete-corner U d s
      circle = TourSource.Marked.circle U d s
    module Old where
      weight : Model.Dart → base ≡ base
      weight = TourSource.Marked.At.weight U d s normal
      positive : Path Model.Polygon (G.vertex (inl normal)) (G.vertex (inl negative))
      positive = TourSource.Marked.At.positive U d s normal
      negative-half : Path Model.Polygon (G.vertex (inl normal)) (G.vertex (inl (Reflection.flip-corner normal)))
      negative-half = TourSource.Marked.At.negative U d s normal
      first-count : cong (W.collapse {D = Model.diagram} weight) positive ≡ loop
      first-count = TourSource.Marked.At.first-count U d s normal
    module Reader = Read.Reading (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
      axis-dec (two-discrete (poles-locally U d)) corner-dec
      (Turns.axis-cycle U (s .fst)) (Turns.Marked.cycle-free U (s .fst)) normal
      using (weight; comparison; normalized-reading; direction; model-path; model-reading; module Circle)
    weights : Reader.weight ≡ Old.weight
    weights t = Count.marked-dart Model.corner Tour.flag-bit normal
      (isPropDiscrete corner-dec Tour.discrete-corner t)
    abstract
      counted : cong (W.collapse {D = Model.diagram} Reader.weight) Old.positive ≡ loop
      counted = cong (λ w → cong (W.collapse {D = Model.diagram} w) Old.positive) weights ∙ Old.first-count
      old-is-equiv : isEquiv (W.collapse {D = Model.diagram} Old.weight)
      old-is-equiv = Collapse.detects Tour.circle (G.vertex (inl normal)) (G.vertex (inl negative))
        Old.positive Old.negative-half (W.collapse {D = Model.diagram} Old.weight) refl refl Old.first-count
        (Negative.Marked.At.second-count U d s normal)
      reader-is-equiv : isEquiv Reader.Circle.read
      reader-is-equiv = rCancelIsEquiv Reader.Circle.read Compression.compress
        (subst isEquiv (funExt Reader.comparison)
          (subst isEquiv (cong (W.collapse {D = Model.diagram}) (sym weights)) old-is-equiv)) compression-is-equiv
    swapped : Signs U i
    swapped = invEq (orientation-at-vertex U d i) (Two.Swap.flip (Poles U d) (poles-locally U d) s)
    direction : orientation-at-vertex U d i .fst swapped ≡ Reader.direction normal
    direction = secEq (orientation-at-vertex U d i) _ ∙ sym (Normal.Marked.normal-side-swap U i d s)
    abstract
      halves : (sym positive-end ∙ cong Compression.compress Old.positive) ∙ negative-end
        ≡ Reader.model-path swapped
      halves = invEq (congEquiv (congEquiv (Reader.Circle.read , reader-is-equiv)))
        (Reader.normalized-reading Old.positive positive-color negative-color ∙ counted
          ∙ sym (Reader.model-reading swapped direction))

  half : (s : Poles U d)
    → Path Model.Polygon (G.vertex (inl normal)) (G.vertex (inl negative))
  half s = Signed.Old.positive s
  model-half : Poles U d → Path (J.join Bool (Signs U i)) (J.inl true) (J.inl false)
  model-half s = Signed.Reader.model-path s (Signed.swapped s)
  abstract
    half-reading : (s : Poles U d)
      → (sym positive-end ∙ cong Compression.compress (half s)) ∙ negative-end ≡ model-half s
    half-reading s = Signed.halves s
