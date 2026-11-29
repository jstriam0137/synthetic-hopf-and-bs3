{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Polar.RawHexagonCompression where

-- Transfer the complete finite compression proof to the exact consensus
-- zero-cell graph.  The new graph has the original vertices and edges;
-- the comparison changes only proposition-valued mixedness evidence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (tt; isSetUnit)
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorCells as E
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as D
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-discrete; two-set)
import SyntheticGeometry.BS3.Polar.MixedCompression as M
import SyntheticGeometry.BS3.Polar.MixedCompressionEquivalence as Proof
import SyntheticGeometry.BS3.Polar.FanData as FD
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.HexagonSectorCriterion as Sector

module Construction (A Side : Type₀) (L : A → Type₀) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁) where
  side-of : (j : A) → L j → Side
  side-of j = k j .fst
  module Raw = E.Raw A Side L (axes-counted shapes) (shape-inhabited shapes)
    (others-counted shapes) (others-inhabited shapes) (two-discrete sides) side-of
    using (Corner; Face; Dart; Polygon)
  module EdgeColor = E.Raw.Color.Edge A Side L (axes-counted shapes) (shape-inhabited shapes)
    (others-counted shapes) (others-inhabited shapes) (two-discrete sides) side-of
    using (mixed-in; mixed-out)
  module FaceColor = E.Raw.Color.Face A Side L (axes-counted shapes) (shape-inhabited shapes)
    (others-counted shapes) (others-inhabited shapes) (two-discrete sides) side-of
    using (mixed-in; mixed-out)
  module Mixed = D.Model A Side L side-of using (Corner; Face; Dart; corner; face)

  private
    color-set = Sum.isSet⊎ (two-set sides) isSetUnit

  corner-to : Mixed.Corner → Raw.Corner
  corner-to ((m , u) , p) = (m , u) , EdgeColor.mixed-in m u p
  corner-from : Raw.Corner → Mixed.Corner
  corner-from ((m , u) , p) = (m , u) , EdgeColor.mixed-out m u p
  corner-section : (c : Raw.Corner) → corner-to (corner-from c) ≡ c
  corner-section c = Σ≡Prop (λ _ → color-set _ _) refl
  corner-retraction : (c : Mixed.Corner) → corner-from (corner-to c) ≡ c
  corner-retraction c = Σ≡Prop (λ _ → isProp¬ _) refl

  face-to : Mixed.Face → Raw.Face
  face-to (f , p) = f , FaceColor.mixed-in f p
  face-from : Raw.Face → Mixed.Face
  face-from (f , p) = f , FaceColor.mixed-out f p
  face-section : (f : Raw.Face) → face-to (face-from f) ≡ f
  face-section f = Σ≡Prop (λ _ → color-set _ _) refl
  face-retraction : (f : Mixed.Face) → face-from (face-to f) ≡ f
  face-retraction f = Σ≡Prop (λ _ → isProp¬ _) refl

  dart-to : Mixed.Dart → Raw.Dart
  dart-to ((f , m) , p , q) = (f , m) , EdgeColor.mixed-in m (λ j → f (j .fst)) p , FaceColor.mixed-in f q
  dart-from : Raw.Dart → Mixed.Dart
  dart-from ((f , m) , p , q) = (f , m) , EdgeColor.mixed-out m (λ j → f (j .fst)) p , FaceColor.mixed-out f q
  dart-section : (e : Raw.Dart) → dart-to (dart-from e) ≡ e
  dart-section e = Σ≡Prop (λ _ → isProp× (color-set _ _) (color-set _ _)) refl
  dart-retraction : (e : Mixed.Dart) → dart-from (dart-to e) ≡ e
  dart-retraction e = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) refl

  corners : Mixed.Corner ≃ Raw.Corner
  corners = isoToEquiv (iso corner-to corner-from corner-section corner-retraction)
  faces : Mixed.Face ≃ Raw.Face
  faces = isoToEquiv (iso face-to face-from face-section face-retraction)
  darts : Mixed.Dart ≃ Raw.Dart
  darts = isoToEquiv (iso dart-to dart-from dart-section dart-retraction)

  raw-corner : Raw.Dart → Raw.Corner
  raw-corner ((f , m) , p , q) = (m , (λ j → f (j .fst))) , p
  raw-face : Raw.Dart → Raw.Face
  raw-face ((f , m) , p , q) = f , q

  module At (normal : Raw.Corner) where
    i = normal .fst .fst
    module C = M.Construction A Side L side-of (shape-discrete shapes)
      (Proof.corner-discrete L k shapes sides) (corner-from normal)
      using (corner-color; corner-color-comparison; side-color; incidence; compress; data-fan; normal-bit; corner-at-normal; normal-bit-comparison)
    normal-bit : Raw.Corner → Bool
    normal-bit c = C.normal-bit (corner-from c)

    normal-bit-comparison : (label : Raw.Corner → Bool) → label normal ≡ true
      → ((c : Raw.Corner) → label c ≡ true → c ≡ normal)
      → (c : Raw.Corner) → normal-bit c ≡ label c
    normal-bit-comparison label at-normal only c = C.normal-bit-comparison
      (λ c → label (corner-to c)) (cong label (corner-section normal) ∙ at-normal)
      (λ c p → sym (corner-retraction c) ∙ cong corner-from (only (corner-to c) p))
      (corner-from c) ∙ cong label (corner-section c)
    corner-color : Raw.Corner → Bool ⊎ L i
    corner-color c = C.corner-color (corner-from c)
    corner-color-comparison : (label : S.Incidence.Vertex A L → Bool)
      → ((c : Raw.Corner) → normal-bit c ≡ label (inr (inl (c .fst))))
      → (c : Raw.Corner) → corner-color c
        ≡ Sector.Coordinates.corner-color A L i (shape-discrete shapes) label (c .fst)
    corner-color-comparison label same c = C.corner-color-comparison label
      (λ z → sym (cong C.normal-bit (corner-retraction z)) ∙ same (corner-to z)) (corner-from c)
    side-color : Raw.Face → L i
    side-color f = f .fst i
    incidence : (e : Raw.Dart)
      → Fan.Coordinates.incident (corner-color (raw-corner e)) (side-color (raw-face e))
    incidence e = C.incidence (dart-from e)
    module Graph = Fan.Graph raw-corner raw-face corner-color side-color incidence
      using (diagram; compress; sector; color)
    compress : Raw.Polygon → J.join Bool (L i)
    compress = Graph.compress

    normal-readback : compress (G.vertex (inl normal)) ≡ J.inl true
    normal-readback = cong Fan.Coordinates.ray C.corner-at-normal

    data-fan : FD.Data (L i)
    FD.Data.Corner data-fan = Raw.Corner
    FD.Data.Face data-fan = Raw.Face
    FD.Data.Dart data-fan = Raw.Dart
    FD.Data.corner data-fan = raw-corner
    FD.Data.face data-fan = raw-face
    FD.Data.corner-color data-fan = corner-color
    FD.Data.side-color data-fan = side-color
    FD.Data.incidence data-fan = incidence

    private
      module Transfer = FD.Relabel (isOfHLevelRespectEquiv 2 (invEquiv (k i)) (two-set sides))
        C.data-fan data-fan corners faces darts
        (λ { ((f , m) , p , q) → refl }) (λ { ((f , m) , p , q) → refl })
        (λ c → cong C.corner-color (sym (corner-retraction c))) (λ _ → refl)
        using (transfer)
    abstract
      compression-is-equiv : isEquiv compress
      compression-is-equiv = Transfer.transfer
        (Proof.compression-is-equiv L k shapes sides (shape-discrete shapes)
          (Proof.corner-discrete L k shapes sides) (corner-from normal))
    equivalence : Raw.Polygon ≃ J.join Bool (L i)
    equivalence = compress , compression-is-equiv
