{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.GraphRelabelFunctor where

-- Compare the exact univalence-defined graph relabelling with its native
-- vertex-and-edge functor, and retain full commuting-square naturality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Cellular.GraphFamily as GF

module Relabel {ℓ : Level} (D E : R.Diagram ℓ)
  (setD : isSet (R.Vertices D)) (setE : isSet (R.Vertices E))
  (vertices : R.Vertices D ≃ R.Vertices E) (edges : R.Edges D ≃ R.Edges E)
  (left : (e : R.Edges D) → vertices .fst (R.source D e) ≡ R.source E (edges .fst e))
  (right : (e : R.Edges D) → vertices .fst (R.target D e) ≡ R.target E (edges .fst e)) where
  module Change = R.Relabel D E vertices edges left right
    using (diagram-path; equivalence; transport-beta; vertex-beta; vertex-transport)

  morphism : F.Morphism D E
  F.vertices morphism = vertices .fst
  F.edges morphism = edges .fst
  F.left morphism = left
  F.right morphism = right

  private
    Diagrams = Σ[ D ∈ R.Diagram ℓ ] isSet (R.Vertices D)
    path : Path Diagrams (D , setD) (E , setE)
    path = ΣPathP (Change.diagram-path , isProp→PathP (λ _ → isPropIsSet) setD setE)
    module Family = GF.Family (fst {A = R.Diagram ℓ} {B = λ D → isSet (R.Vertices D)}) snd
      using (morphism; transport-realize; transport-realize-vertex)

  abstract
    normalization : (x : R.Realization D) → Change.equivalence .fst x ≡ F.realize morphism x
    normalization x = sym (Change.transport-beta x) ∙ Family.transport-realize path x
      ∙ F.relabel setE (Family.morphism path) morphism (uaβ vertices) (uaβ edges) x

    normalization-vertex : (v : R.Vertices D) → normalization (G.vertex v) ≡ Change.vertex-beta v
    normalization-vertex v = cong (sym (Change.transport-beta (G.vertex v)) ∙_)
      (cong (Family.transport-realize path (G.vertex v) ∙_)
        (cong (cong G.vertex) (setE _ _ (uaβ vertices v) (fromPathP (ua-gluePath vertices {x = v} refl))))
        ∙ Family.transport-realize-vertex path (ua-gluePath vertices {x = v} refl)
        ∙ sym (Change.vertex-transport v))
      ∙ assoc (sym (Change.transport-beta (G.vertex v))) (Change.transport-beta (G.vertex v)) (Change.vertex-beta v)
      ∙ cong (_∙ Change.vertex-beta v) (lCancel (Change.transport-beta (G.vertex v)))
      ∙ sym (lUnit (Change.vertex-beta v))

  module Square (f : F.Morphism D D) (g : F.Morphism E E)
    (node : (v : R.Vertices D) → F.vertices g (vertices .fst v) ≡ vertices .fst (F.vertices f v))
    (dart : (e : R.Edges D) → F.edges g (edges .fst e) ≡ edges .fst (F.edges f e)) where
    abstract
      commutes : (x : R.Realization D)
        → F.realize g (Change.equivalence .fst x) ≡ Change.equivalence .fst (F.realize f x)
      commutes x = cong (F.realize g) (normalization x)
        ∙ sym (F.realize-compose morphism g x)
        ∙ F.relabel setE (F.compose morphism g) (F.compose f morphism) node dart x
        ∙ F.realize-compose f morphism x
        ∙ sym (normalization (F.realize f x))
