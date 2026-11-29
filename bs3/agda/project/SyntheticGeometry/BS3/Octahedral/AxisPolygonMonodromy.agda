{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisPolygonMonodromy where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; map; isSet⊎)
open import Cubical.Relation.Nullary using (isProp¬; Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.CapGluing as Graph
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as G
import SyntheticGeometry.BS3.Cellular.GraphFamily as GF
import SyntheticGeometry.BS3.Cellular.PolygonWalk as W
import SyntheticGeometry.BS3.Physical.ParametricGraphReading as Reading
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as A
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)

module Chart (Ax : Type) (L : Ax → Type) (i : Ax)
  (shapes : PT.∥ Ax ≃ S.Axis ∥₁) (signs : (j : Ax) → PT.∥ L j ≃ Bool ∥₁) where
  module Anti where
    Parameters : Type₁
    Parameters = A.Chart.Parameters Ax L i shapes signs
    origin-parameters : Parameters
    origin-parameters = A.Chart.origin-parameters Ax L i shapes signs
    signed-loop : origin-parameters ≡ origin-parameters
    signed-loop = A.Chart.signed-loop Ax L i shapes signs
    equator : Parameters → Type
    equator = A.Chart.equator Ax L i shapes signs
    equator-reflection : equator origin-parameters ≃ equator origin-parameters
    equator-reflection = A.Chart.equator-reflection Ax L i shapes signs
  module Model = Cells.Model Ax L i
  module Flip (j : Ax) = Two.Swap (L j) (signs j)
  axes-set : isSet Ax
  axes-set = Discrete→isSet (shape-discrete shapes)
  flip-corner : Model.Corner → Model.Corner
  flip-corner (j , v) = j , Flip.flip (fst j) v
  flip-side : Model.Side → Model.Side
  flip-side u j = Flip.flip (fst j) (u j)
  flip-node : Model.Node → Model.Node
  flip-node = map flip-corner flip-side
  flip-dart : Model.Dart → Model.Dart
  flip-dart (u , j) = flip-side u , j
  raw-diagram : Anti.Parameters → R.Diagram ℓ-zero
  R.Vertices (raw-diagram p) = Cells.Model.Node Ax (fst p) i
  R.Edges (raw-diagram p) = Cells.Model.Dart Ax (fst p) i
  R.source (raw-diagram p) = Cells.Model.source Ax (fst p) i
  R.target (raw-diagram p) = Cells.Model.target Ax (fst p) i
  raw : Anti.Parameters → Type
  raw p = R.Realization (raw-diagram p)
  raw-sets : (p : Anti.Parameters) → isSet (R.Vertices (raw-diagram p))
  raw-sets p = isSet⊎
    (isSetΣ (isSetΣ axes-set (λ _ → isProp→isSet (isProp¬ _))) (λ j → two-set (snd p (fst j))))
    (isSetΠ (λ j → two-set (snd p (fst j))))
  reflect : G.Morphism (raw-diagram Anti.origin-parameters) (raw-diagram Anti.origin-parameters)
  G.vertices reflect = flip-node
  G.edges reflect = flip-dart
  G.left reflect d = refl
  G.right reflect d = refl
  corner-along : (x : Model.Corner)
    → PathP (λ t → Cells.Model.Corner Ax (fst (Anti.signed-loop t)) i) x (flip-corner x)
  corner-along (j , a) t = j , ua-gluePath (Flip.equivalence (fst j)) {x = a} refl t
  side-along : (u : Model.Side)
    → PathP (λ t → Cells.Model.Side Ax (fst (Anti.signed-loop t)) i) u (flip-side u)
  side-along u t j = ua-gluePath (Flip.equivalence (fst j)) {x = u j} refl t
  node-along : (x : Model.Node)
    → PathP (λ t → R.Vertices (raw-diagram (Anti.signed-loop t))) x (flip-node x)
  node-along (inl x) t = inl (corner-along x t)
  node-along (inr u) t = inr (side-along u t)
  dart-along : (d : Model.Dart)
    → PathP (λ t → R.Edges (raw-diagram (Anti.signed-loop t))) d (flip-dart d)
  dart-along (u , j) t = side-along u t , j
  module Family = GF.Family raw-diagram raw-sets
  abstract
    raw-reflection : (y : Model.Polygon) → subst raw Anti.signed-loop y ≡ G.realize reflect y
    raw-reflection y = Family.transport-realize Anti.signed-loop y
      ∙ G.relabel (raw-sets Anti.origin-parameters) (Family.morphism Anti.signed-loop) reflect
        (λ x → fromPathP (node-along x)) (λ d → fromPathP (dart-along d)) y
    raw-reflection-vertex : (x : Model.Node)
      → raw-reflection (Graph.vertex x)
        ≡ fromPathP (λ t → Graph.vertex {V = R.Vertices (raw-diagram (Anti.signed-loop t))}
          {E = R.Edges (raw-diagram (Anti.signed-loop t))}
          {l = R.source (raw-diagram (Anti.signed-loop t))}
          {r = R.target (raw-diagram (Anti.signed-loop t))} (node-along x t))
    raw-reflection-vertex x = Family.transport-realize-vertex Anti.signed-loop (node-along x)
  subdivision : (p : Anti.Parameters) → raw p ≃ Anti.equator p
  subdivision p = E.Chart.subdivision Ax (fst p) i shapes (snd p)

  module SubdivisionVertex (x : Model.Node) where
    raw-path : PathP (λ t → raw (Anti.signed-loop t))
      (Graph.vertex x) (Graph.vertex (flip-node x))
    raw-path t = Graph.vertex (node-along x t)
    zero-path : PathP (λ t → Anti.equator (Anti.signed-loop t))
      (Graph.vertex (E.Chart.Raw.node Ax L i shapes signs x))
      (Graph.vertex (E.Chart.Raw.node Ax L i shapes signs (flip-node x)))
    zero-path t = Graph.vertex (E.Chart.Raw.node Ax (Anti.signed-loop t .fst) i
      shapes (Anti.signed-loop t .snd) (node-along x t))
    beta : (y : Model.Node) → subdivision Anti.origin-parameters .fst (Graph.vertex y)
      ≡ Graph.vertex (E.Chart.Raw.node Ax L i shapes signs y)
    beta = E.Chart.subdivision-vertex Ax L i shapes signs
    read : PathP (λ t → subdivision (Anti.signed-loop t) .fst (raw-path t) ≡ zero-path t)
      (beta x) (beta (flip-node x))
    read t = E.Chart.subdivision-vertex Ax (Anti.signed-loop t .fst) i shapes
      (Anti.signed-loop t .snd) (node-along x t)
    seam : Anti.equator-reflection .fst (subdivision Anti.origin-parameters .fst (Graph.vertex x))
      ≡ subdivision Anti.origin-parameters .fst (subst raw Anti.signed-loop (Graph.vertex x))
    seam = substCommSlice raw Anti.equator (λ p → subdivision p .fst) Anti.signed-loop (Graph.vertex x)
    abstract
      square : (seam ∙ cong (subdivision Anti.origin-parameters .fst) (raw-reflection (Graph.vertex x)))
          ∙ beta (flip-node x)
        ≡ cong (Anti.equator-reflection .fst) (beta x) ∙ fromPathP zero-path
      square = cong (λ p → (seam ∙ cong (subdivision Anti.origin-parameters .fst) p) ∙ beta (flip-node x))
          (raw-reflection-vertex x)
        ∙ Reading.reading raw Anti.equator (λ p → subdivision p .fst)
          Anti.signed-loop raw-path zero-path (beta x) (beta (flip-node x)) read

  module Transfer (raw-halfwalk : (y : Model.Polygon) → y ≡ subst raw Anti.signed-loop y) where
    equator-walk : (y : Model.Polygon)
      → fst (subdivision Anti.origin-parameters) y
        ≡ fst Anti.equator-reflection (fst (subdivision Anti.origin-parameters) y)
    equator-walk y = cong (fst (subdivision Anti.origin-parameters)) (raw-halfwalk y)
      ∙ sym (substCommSlice raw Anti.equator (λ p → fst (subdivision p)) Anti.signed-loop y)
    module Induction = W.DependentEquivalence (λ y → y ≡ fst Anti.equator-reflection y)
    halfwalk : (y : Anti.equator Anti.origin-parameters) → y ≡ fst Anti.equator-reflection y
    halfwalk = Induction.induction (subdivision Anti.origin-parameters) equator-walk
    halfwalk-at : (y : Model.Polygon)
      → halfwalk (fst (subdivision Anti.origin-parameters) y) ≡ equator-walk y
    halfwalk-at = Induction.beta (subdivision Anti.origin-parameters) equator-walk
