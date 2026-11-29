{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.SubdividedJoin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.HITs.Join as J
import Cubical.HITs.S1 as Circle
import Cubical.HITs.Susp as Susp
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R

module Subdivision {ℓA ℓB : Level} (A : Type ℓA) (B : Type ℓB) where
  Node : Type (ℓ-max ℓA ℓB)
  Node = (A ⊎ B) ⊎ (A × B)
  Dart : Type (ℓ-max ℓA ℓB)
  Dart = (A × B) × Bool
  source target : Dart → Node
  source ((a , b) , false) = inl (inl a)
  source ((a , b) , true) = inl (inr b)
  target ((a , b) , s) = inr (a , b)

  diagram : R.Diagram (ℓ-max ℓA ℓB)
  R.Vertices diagram = Node
  R.Edges diagram = Dart
  R.source diagram = source
  R.target diagram = target
  Graph : Type (ℓ-max ℓA ℓB)
  Graph = R.Realization diagram

  forward : Graph → J.join A B
  forward (G.vertex (inl (inl a))) = J.inl a
  forward (G.vertex (inl (inr b))) = J.inr b
  forward (G.vertex (inr (a , b))) = J.inr b
  forward (G.edge ((a , b) , false) i) = J.push a b i
  forward (G.edge ((a , b) , true) i) = J.inr b

  backward : J.join A B → Graph
  backward (J.inl a) = G.vertex (inl (inl a))
  backward (J.inr b) = G.vertex (inl (inr b))
  backward (J.push a b i) = (G.edge ((a , b) , false) ∙ sym (G.edge ((a , b) , true))) i

  forward-backward : (x : J.join A B) → forward (backward x) ≡ x
  forward-backward (J.inl a) = refl
  forward-backward (J.inr b) = refl
  forward-backward (J.push a b i) j =
    (cong-∙ forward (G.edge ((a , b) , false)) (sym (G.edge ((a , b) , true)))
      ∙ sym (rUnit (J.push a b))) j i

  backward-forward : (x : Graph) → backward (forward x) ≡ x
  backward-forward (G.vertex (inl (inl a))) = refl
  backward-forward (G.vertex (inl (inr b))) = refl
  backward-forward (G.vertex (inr (a , b))) = G.edge ((a , b) , true)
  backward-forward (G.edge ((a , b) , false) i) j =
    compPath-filler (G.edge ((a , b) , false)) (sym (G.edge ((a , b) , true))) (~ j) i
  backward-forward (G.edge ((a , b) , true) i) j = G.edge ((a , b) , true) (i ∧ j)

  equivalence : Graph ≃ J.join A B
  equivalence = isoToEquiv (iso forward backward forward-backward backward-forward)

module Four = Subdivision Bool Bool

four-circle : Four.Graph ≃ Circle.S¹
four-circle = compEquiv Four.equivalence
  (compEquiv (invEquiv Susp.Susp≃joinBool) (invEquiv Susp.S¹≃SuspBool))
