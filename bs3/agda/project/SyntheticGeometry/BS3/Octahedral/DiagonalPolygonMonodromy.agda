{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalPolygonMonodromy where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
open import Cubical.Relation.Nullary using (isProp¬; Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.CapGluing as Graph
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as G
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Cellular.GraphFamily as GF
import SyntheticGeometry.BS3.Cellular.CoordinatedAntipode as CA
import SyntheticGeometry.BS3.Cellular.PolygonWalk as W
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection as R
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedSubdivision as E
import SyntheticGeometry.BS3.Octahedral.DiagonalAntipode as A
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)

module Chart (Ax Side : Type) (L : Ax → Type) (k : (j : Ax) → L j ≃ Side)
  (shapes : PT.∥ Ax ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁)
  (signs : (j : Ax) → PT.∥ L j ≃ Bool ∥₁) where
  module Motion where
    Parameters : Type₁
    Parameters = CA.Family.Parameters Ax Side L k sides signs
    origin-parameters : Parameters
    origin-parameters = CA.Family.origin-parameters Ax Side L k sides signs
    signed-loop : origin-parameters ≡ origin-parameters
    signed-loop = CA.Family.signed-loop Ax Side L k sides signs
    pole : Parameters → Type
    pole = CA.Family.pole Ax Side L k sides signs
    labels : Parameters → Ax → Type
    labels p = fst (snd p)
    coordinates : (p : Parameters) (j : Ax) → labels p j ≃ pole p
    coordinates p = snd (snd p)
    equator : Parameters → Type
    equator = A.Chart.equator Ax Side L k shapes sides signs
    equator-reflection : equator origin-parameters ≃ equator origin-parameters
    equator-reflection = A.Chart.equator-reflection Ax Side L k shapes sides signs
  module Model = M.Model Ax Side L (λ j → fst (k j))
  module Reflection = R.WithSigns Ax Side L k sides signs
    using (flip-corner; flip-face; flip-dart; flip-node)
  axes-set : isSet Ax
  axes-set = Discrete→isSet (shape-discrete shapes)
  raw-diagram : Motion.Parameters → G.Diagram ℓ-zero
  raw-diagram p = M.Model.diagram Ax (Motion.pole p) (Motion.labels p) (λ j → fst (Motion.coordinates p j))
  raw : Motion.Parameters → Type
  raw p = G.Realization (raw-diagram p)
  label-set : (p : Motion.Parameters) (j : Ax) → isSet (Motion.labels p j)
  label-set p j = isOfHLevelRespectEquiv 2 (invEquiv (Motion.coordinates p j)) (two-set (snd (fst p)))
  raw-sets : (p : Motion.Parameters) → isSet (G.Vertices (raw-diagram p))
  raw-sets p = isSet⊎
    (isSetΣ (isSetΣ axes-set (λ m → isSetΠ (λ j → label-set p (fst j)))) (λ _ → isProp→isSet (isProp¬ _)))
    (isSetΣ (isSetΠ (label-set p)) (λ _ → isProp→isSet (isProp¬ _)))
  reflect : F.Morphism (raw-diagram Motion.origin-parameters) (raw-diagram Motion.origin-parameters)
  F.vertices reflect = Reflection.flip-node
  F.edges reflect = Reflection.flip-dart
  F.left reflect ((f , m) , p , q) = cong inl (Σ≡Prop (λ _ → isProp¬ _) refl)
  F.right reflect ((f , m) , p , q) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)

  edge-along : (m : Ax) (u : (j : S.OtherAxis Ax m) → L (fst j))
    → PathP (λ t → (j : S.OtherAxis Ax m) → Motion.labels (Motion.signed-loop t) (fst j))
      u (λ j → Two.Swap.flip (L (fst j)) (signs (fst j)) (u j))
  edge-along m u t j = ua-gluePath (Two.Swap.equivalence (L (fst j)) (signs (fst j))) {x = u j} refl t
  face-along : (f : (j : Ax) → L j)
    → PathP (λ t → (j : Ax) → Motion.labels (Motion.signed-loop t) j)
      f (λ j → Two.Swap.flip (L j) (signs j) (f j))
  face-along f t j = ua-gluePath (Two.Swap.equivalence (L j) (signs j)) {x = f j} refl t
  corner-along : (x : Model.Corner)
    → PathP (λ t → M.Model.Corner Ax (Motion.pole (Motion.signed-loop t))
      (Motion.labels (Motion.signed-loop t)) (λ j → fst (Motion.coordinates (Motion.signed-loop t) j)))
      x (Reflection.flip-corner x)
  corner-along ((m , u) , p) t = (m , edge-along m u t)
    , isProp→PathP (λ t → isProp¬ (M.Model.edge-constant Ax (Motion.pole (Motion.signed-loop t))
        (Motion.labels (Motion.signed-loop t)) (λ j → fst (Motion.coordinates (Motion.signed-loop t) j))
        (m , edge-along m u t))) p (snd (Reflection.flip-corner ((m , u) , p))) t
  side-along : (x : Model.Face)
    → PathP (λ t → M.Model.Face Ax (Motion.pole (Motion.signed-loop t))
      (Motion.labels (Motion.signed-loop t)) (λ j → fst (Motion.coordinates (Motion.signed-loop t) j)))
      x (Reflection.flip-face x)
  side-along (f , p) t = face-along f t
    , isProp→PathP (λ t → isProp¬ (M.Model.face-constant Ax (Motion.pole (Motion.signed-loop t))
        (Motion.labels (Motion.signed-loop t)) (λ j → fst (Motion.coordinates (Motion.signed-loop t) j))
        (face-along f t))) p (snd (Reflection.flip-face (f , p))) t
  node-along : (x : Model.Node)
    → PathP (λ t → G.Vertices (raw-diagram (Motion.signed-loop t))) x (Reflection.flip-node x)
  node-along (inl x) t = inl (corner-along x t)
  node-along (inr f) t = inr (side-along f t)
  dart-along : (x : Model.Dart)
    → PathP (λ t → G.Edges (raw-diagram (Motion.signed-loop t))) x (Reflection.flip-dart x)
  dart-along ((f , m) , p , q) t = (face-along f t , m)
    , isProp→PathP (λ t → isProp×
      (isProp¬ (M.Model.edge-constant Ax (Motion.pole (Motion.signed-loop t))
        (Motion.labels (Motion.signed-loop t)) (λ j → fst (Motion.coordinates (Motion.signed-loop t) j))
        (m , λ j → face-along f t (fst j))))
      (isProp¬ (M.Model.face-constant Ax (Motion.pole (Motion.signed-loop t))
        (Motion.labels (Motion.signed-loop t)) (λ j → fst (Motion.coordinates (Motion.signed-loop t) j))
        (face-along f t)))) (p , q)
      (snd (Reflection.flip-dart ((f , m) , p , q))) t
  module Family = GF.Family raw-diagram raw-sets
  abstract
    raw-reflection : (y : Model.Polygon) → subst raw Motion.signed-loop y ≡ F.realize reflect y
    raw-reflection y = Family.transport-realize Motion.signed-loop y
      ∙ F.relabel (raw-sets Motion.origin-parameters) (Family.morphism Motion.signed-loop) reflect
        (λ x → fromPathP (node-along x)) (λ d → fromPathP (dart-along d)) y
    raw-reflection-vertex : (x : Model.Node)
      → raw-reflection (Graph.vertex x)
        ≡ fromPathP (λ t → Graph.vertex {V = G.Vertices (raw-diagram (Motion.signed-loop t))}
          {E = G.Edges (raw-diagram (Motion.signed-loop t))}
          {l = G.source (raw-diagram (Motion.signed-loop t))}
          {r = G.target (raw-diagram (Motion.signed-loop t))} (node-along x t))
    raw-reflection-vertex x = Family.transport-realize-vertex Motion.signed-loop (node-along x)
  subdivision : (p : Motion.Parameters) → raw p ≃ Motion.equator p
  subdivision p = E.subdivision Ax (Motion.pole p) (Motion.labels p) (Motion.coordinates p)
    shapes (snd (fst p))
  module Transfer (raw-halfwalk : (y : Model.Polygon) → y ≡ subst raw Motion.signed-loop y) where
    equator-walk : (y : Model.Polygon) → fst (subdivision Motion.origin-parameters) y
      ≡ fst Motion.equator-reflection (fst (subdivision Motion.origin-parameters) y)
    equator-walk y = cong (fst (subdivision Motion.origin-parameters)) (raw-halfwalk y)
      ∙ sym (substCommSlice raw Motion.equator (λ p → fst (subdivision p)) Motion.signed-loop y)
    module Induction = W.DependentEquivalence (λ y → y ≡ fst Motion.equator-reflection y)
    halfwalk : (y : Motion.equator Motion.origin-parameters) → y ≡ fst Motion.equator-reflection y
    halfwalk = Induction.induction (subdivision Motion.origin-parameters) equator-walk
    halfwalk-at : (y : Model.Polygon)
      → halfwalk (fst (subdivision Motion.origin-parameters) y) ≡ equator-walk y
    halfwalk-at = Induction.beta (subdivision Motion.origin-parameters) equator-walk
