{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SquareSubdivisionNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.SquareSubdivision as S

module Natural {ℓ : Level} (A B : Type ℓ) (h : A → A) (k : B → B) where
  module Sub = S.Subdivision A B using (Node; Dart; Graph; diagram; equivalence)
  node : Sub.Node → Sub.Node
  node (inl (a , b)) = inl (h a , k b)
  node (inr (inl a)) = inr (inl (h a))
  node (inr (inr b)) = inr (inr (k b))
  dart : Sub.Dart → Sub.Dart
  dart ((a , b) , t) = (h a , k b) , t

  morphism : F.Morphism Sub.diagram Sub.diagram
  F.vertices morphism = node
  F.edges morphism = dart
  F.left morphism z = refl
  F.right morphism ((a , b) , true) = refl
  F.right morphism ((a , b) , false) = refl

  turn : Sub.Graph → Sub.Graph
  turn (G.vertex v) = G.vertex (node v)
  turn (G.edge ((a , b) , true) t) = G.edge ((h a , k b) , true) t
  turn (G.edge ((a , b) , false) t) = G.edge ((h a , k b) , false) t

  normalize : (x : Sub.Graph) → F.realize morphism x ≡ turn x
  normalize (G.vertex v) = refl
  normalize (G.edge ((a , b) , true) t) j =
    doubleCompPath-filler refl (G.edge ((h a , k b) , true)) refl (~ j) t
  normalize (G.edge ((a , b) , false) t) j =
    doubleCompPath-filler refl (G.edge ((h a , k b) , false)) refl (~ j) t

  forward-natural : (x : Sub.Graph)
    → Sub.equivalence .fst (turn x) ≡ J.join→ h k (Sub.equivalence .fst x)
  forward-natural (G.vertex (inl (a , b))) = refl
  forward-natural (G.vertex (inr (inl a))) = refl
  forward-natural (G.vertex (inr (inr b))) = refl
  forward-natural (G.edge ((a , b) , true) t) = refl
  forward-natural (G.edge ((a , b) , false) t) = refl

  inverse-natural : (x : J.join A B)
    → F.realize morphism (invEq Sub.equivalence x) ≡ invEq Sub.equivalence (J.join→ h k x)
  inverse-natural x = normalize (invEq Sub.equivalence x)
    ∙ sym (retEq Sub.equivalence (turn (invEq Sub.equivalence x)))
    ∙ cong (invEq Sub.equivalence)
      (forward-natural (invEq Sub.equivalence x) ∙ cong (J.join→ h k) (secEq Sub.equivalence x))
