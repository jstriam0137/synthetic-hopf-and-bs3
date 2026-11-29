{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalTourProperty where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; not; isSetBool)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (isPropUnit*)
open import Cubical.Relation.Nullary using (Discrete; ¬_; isProp¬)
import SyntheticGeometry.BS3.Cellular.DirectedIncidence as D
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as O

avoids-prop : {ℓ : Level} {A : Type ℓ} (f : A → A) (x : A) (n : ℕ) (y : A)
  → isProp (Count.Avoids f x n y)
avoids-prop f x zero y = isPropUnit*
avoids-prop f x (suc n) y = isProp× (isProp¬ _) (avoids-prop f x n (f y))

module Incidence (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (decide : Discrete Side) (next : A → A)
  (ci : isEquiv (O.Mixed.corner-map A Side L (λ j → fst (k j)) decide next))
  (fi : isEquiv (O.Mixed.face-map A Side L (λ j → fst (k j)) decide next)) where
  open O.Mixed A Side L (λ j → fst (k j)) decide next public
  module Directed = D.Oriented Corner Face Dart corner face bit ci fi
  advance : Corner → Corner
  advance x = corner (Directed.outgoing (inr (face (Directed.outgoing (inl x)))))

StepProperty : (A Side : Type) (L : A → Type) → ((j : A) → L j ≃ Side)
  → Discrete Side → (A → A) → Type
StepProperty A Side L k decide next =
  ((ci : isEquiv (O.Mixed.corner-map A Side L (λ j → fst (k j)) decide next))
   (fi : isEquiv (O.Mixed.face-map A Side L (λ j → fst (k j)) decide next))
   (x : O.Mixed.Corner A Side L (λ j → fst (k j)) decide next)
   → Count.Avoids (Incidence.advance A Side L k decide next ci fi) x 3
       (Incidence.advance A Side L k decide next ci fi x))
  × ((d : O.Mixed.Dart A Side L (λ j → fst (k j)) decide next)
   → O.Mixed.bit A Side L (λ j → fst (k j)) decide (λ j → next (next j)) d
     ≡ not (O.Mixed.bit A Side L (λ j → fst (k j)) decide next d))
Property : (A Side : Type) (L : A → Type) → ((j : A) → L j ≃ Side) → Type
Property A Side L k = (decide : Discrete Side) (next : A → A)
  → ((j : A) → ¬ (next j ≡ j)) → ((j : A) → next (next (next j)) ≡ j)
  → StepProperty A Side L k decide next
property-prop : (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  → isProp (Property A Side L k)
property-prop A Side L k = isPropΠ4 λ decide next _ _ → isProp×
  (isPropΠ3 λ ci fi x → avoids-prop (Incidence.advance A Side L k decide next ci fi) x 3 _)
  (isPropΠ λ _ → isSetBool _ _)
