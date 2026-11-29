{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.MixedCompressionCoordinates where

-- The literal mixed/consensus graph comparison, on every edge, and its
-- relation to the retained univalent subdivision and compression.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (isSetUnit; isPropUnit*)
open import Cubical.Relation.Nullary using (Discrete→isSet; isProp¬)
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphFunctor as GF
import SyntheticGeometry.BS3.Physical.GraphRelabelFunctor as RF
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
import SyntheticGeometry.BS3.Polar.RawHexagonCompression as Raw
import SyntheticGeometry.BS3.Polar.MixedCompression as C
import SyntheticGeometry.BS3.Polar.MixedCompressionEquivalence as Proof
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-discrete; two-set)

module Coordinates (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁) where
  module Compare = M.Compare A Side L (axes-counted shapes) (shape-inhabited shapes)
    (others-counted shapes) (others-inhabited shapes) (two-discrete sides) (λ j → k j .fst)
    using (node-to; node-from; node-section; node-retraction; dart-to; dart-from;
      dart-section; dart-retraction; equivalence; equivalence-readback; module Mixed; module Raw)
  module R = Raw.Construction A Side L k shapes sides
    using (corner-to; corner-from; corner-retraction; dart-retraction; module At)
  module Mixed = Compare.Mixed using (Node; Corner; Face; Dart; corner; face; Polygon; diagram)
  module Consensus = Compare.Raw using (Node; Polygon; diagram)
  setA = Discrete→isSet (shape-discrete shapes)
  setL : (j : A) → isSet (L j)
  setL j = isOfHLevelRespectEquiv 2 (invEquiv (k j)) (two-set sides)
  set-edge : (m : A) → isSet ((j : S.OtherAxis A m) → L (j .fst))
  set-edge m = isSetΠ (λ j → setL (j .fst))
  mixed-set : isSet Mixed.Node
  mixed-set = isSet⊎
    (isSetΣ (isSetΣ setA set-edge) (λ _ → isProp→isSet (isProp¬ _)))
    (isSetΣ (isSetΠ setL) (λ _ → isProp→isSet (isProp¬ _)))
  raw-set : isSet Consensus.Node
  raw-set = isSet⊎
    (isSetΣ (isSetΣ setA set-edge) (λ _ → isProp→isSet (Sum.isSet⊎ (two-set sides) isSetUnit _ _)))
    (isSetΣ (isSetΠ setL) (λ _ → isProp→isSet (Sum.isSet⊎ (two-set sides) isSetUnit _ _)))
  module Forward = RF.Relabel Consensus.diagram Mixed.diagram raw-set mixed-set
    (isoToEquiv (iso Compare.node-to Compare.node-from Compare.node-section Compare.node-retraction))
    (isoToEquiv (iso Compare.dart-to Compare.dart-from Compare.dart-section Compare.dart-retraction))
    (λ { ((f , m) , p , q) → refl }) (λ { ((f , m) , p , q) → refl })
    using (morphism; normalization)
  backward : GF.Morphism Mixed.diagram Consensus.diagram
  GF.vertices backward = Compare.node-from
  GF.edges backward = Compare.dart-from
  GF.left backward ((f , m) , p , q) = refl
  GF.right backward ((f , m) , p , q) = refl
  literal : Mixed.Polygon → Consensus.Polygon
  literal (G.vertex v) = G.vertex (Compare.node-from v)
  literal (G.edge e i) = G.edge (Compare.dart-from e) i
  literal-reading : (x : Mixed.Polygon) → GF.realize backward x ≡ literal x
  literal-reading (G.vertex v) = refl
  literal-reading (G.edge ((f , m) , p , q) i) j =
    doubleCompPath-filler refl (G.edge (Compare.dart-from ((f , m) , p , q))) refl (~ j) i
  abstract
    forward-literal : (x : Mixed.Polygon) → Compare.equivalence .fst (literal x) ≡ x
    forward-literal x = Compare.equivalence-readback (literal x) ∙ Forward.normalization (literal x)
      ∙ cong (GF.realize Forward.morphism) (sym (literal-reading x))
      ∙ sym (GF.realize-compose backward Forward.morphism x)
      ∙ GF.relabel mixed-set (GF.compose backward Forward.morphism) (GF.identity Mixed.diagram)
        Compare.node-section Compare.dart-section x
      ∙ GF.realize-identity Mixed.diagram x
    inverse-reading : (x : Mixed.Polygon) → invEq Compare.equivalence x ≡ literal x
    inverse-reading x = cong (invEq Compare.equivalence) (sym (forward-literal x))
      ∙ retEq Compare.equivalence (literal x)

  module At (normal : Raw.Construction.Raw.Corner A Side L k shapes sides) where
    i = normal .fst .fst
    module Original = R.At normal using (compress; corner-color; side-color; incidence)
    module Compression = C.Construction A Side L (λ j → k j .fst) (shape-discrete shapes)
      (Proof.corner-discrete L k shapes sides) (R.corner-from normal)
      using (compress; corner-color; side-color; incidence)
    colors : (c : Mixed.Corner)
      → Compression.corner-color c ≡ Original.corner-color (R.corner-to c)
    colors c = cong Compression.corner-color (sym (R.corner-retraction c))
    private
      incident-prop : (c : Bool Sum.⊎ L i) (s : L i) → isProp (Fan.Coordinates.incident c s)
      incident-prop (inl b) s = isPropUnit*
      incident-prop (inr u) s = setL i u s
      incidence-along : (e : Mixed.Dart)
        → PathP (λ t → Fan.Coordinates.incident (colors (Mixed.corner e) t) (Mixed.face e .fst i))
          (Compression.incidence e) (Original.incidence (Compare.dart-from e))
      incidence-along e = isProp→PathP
        (λ t → incident-prop (colors (Mixed.corner e) t) (Mixed.face e .fst i))
        (Compression.incidence e) (Original.incidence (Compare.dart-from e))
    compression-reading : (x : Mixed.Polygon) → Compression.compress x ≡ Original.compress (literal x)
    compression-reading (G.vertex (inl c)) = cong Fan.Coordinates.ray (colors c)
    compression-reading (G.vertex (inr f)) = refl
    compression-reading (G.edge e j) t =
      Fan.Coordinates.draw (colors (Mixed.corner e) t) (Mixed.face e .fst i) (incidence-along e t) j
