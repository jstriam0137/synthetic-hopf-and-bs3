{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.SquareSubdivision where

-- The source's corner-to-side subdivision of a complete bipartite graph,
-- with the middle vertex read at the right join endpoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.SubdividedJoin as Sub
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R

module Subdivision {ℓ : Level} (A B : Type ℓ) where
  Node = (A × B) ⊎ (A ⊎ B)
  Dart = (A × B) × Bool
  source target : Dart → Node
  source ((a , b) , t) = inl (a , b)
  target ((a , b) , true) = inr (inl a)
  target ((a , b) , false) = inr (inr b)
  diagram : R.Diagram ℓ
  R.Vertices diagram = Node
  R.Edges diagram = Dart
  R.source diagram = source
  R.target diagram = target
  Graph = R.Realization diagram
  module Other = Sub.Subdivision A B using (Graph; equivalence)

  to-other : Graph → Other.Graph
  to-other (G.vertex (inl p)) = G.vertex (inr p)
  to-other (G.vertex (inr p)) = G.vertex (inl p)
  to-other (G.edge ((a , b) , true) i) = G.edge ((a , b) , false) (~ i)
  to-other (G.edge ((a , b) , false) i) = G.edge ((a , b) , true) (~ i)
  from-other : Other.Graph → Graph
  from-other (G.vertex (inl p)) = G.vertex (inr p)
  from-other (G.vertex (inr p)) = G.vertex (inl p)
  from-other (G.edge ((a , b) , true) i) = G.edge ((a , b) , false) (~ i)
  from-other (G.edge ((a , b) , false) i) = G.edge ((a , b) , true) (~ i)
  to-from : (x : Other.Graph) → to-other (from-other x) ≡ x
  to-from (G.vertex (inl p)) = refl
  to-from (G.vertex (inr p)) = refl
  to-from (G.edge ((a , b) , true) i) = refl
  to-from (G.edge ((a , b) , false) i) = refl
  from-to : (x : Graph) → from-other (to-other x) ≡ x
  from-to (G.vertex (inl p)) = refl
  from-to (G.vertex (inr p)) = refl
  from-to (G.edge ((a , b) , true) i) = refl
  from-to (G.edge ((a , b) , false) i) = refl

  equivalence : Graph ≃ J.join A B
  equivalence = compEquiv (isoToEquiv (iso to-other from-other to-from from-to)) Other.equivalence
  left-beta : (a : A) → invEq equivalence (J.inl a) ≡ G.vertex (inr (inl a))
  left-beta a = refl
  right-beta : (b : B) → invEq equivalence (J.inr b) ≡ G.vertex (inr (inr b))
  right-beta b = refl
