{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalHalfTurnProperty where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Cellular.DirectedIncidence as D
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as O
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection as R

iterate : {ℓ : Level} {X : Type ℓ} → (X → X) → ℕ → X → X
iterate f zero x = x
iterate f (suc n) x = iterate f n (f x)

module Incidence (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (decide : Discrete Side) (next : A → A)
  (ci : isEquiv (O.Mixed.corner-map A Side L (λ j → fst (k j)) decide next))
  (fi : isEquiv (O.Mixed.face-map A Side L (λ j → fst (k j)) decide next)) where
  module M = O.Mixed A Side L (λ j → fst (k j)) decide next
  module Directed = D.Oriented M.Corner M.Face M.Dart M.corner M.face M.bit ci fi

Property : (A Side : Type) (L : A → Type) → ((j : A) → L j ≃ Side) → Type
Property A Side L k = (setA : isSet A) (sides : PT.∥ Side ≃ Bool ∥₁)
  (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) (decide : Discrete Side) (next : A → A)
  (free : (j : A) → ¬ (next j ≡ j)) (period : (j : A) → next (next (next j)) ≡ j)
  (ci : isEquiv (O.Mixed.corner-map A Side L (λ j → fst (k j)) decide next))
  (fi : isEquiv (O.Mixed.face-map A Side L (λ j → fst (k j)) decide next))
  (x : Incidence.Directed.Node A Side L k decide next ci fi)
  → iterate (Incidence.Directed.next A Side L k decide next ci fi) 6 x
    ≡ R.WithSigns.flip-node A Side L k sides signs x

property-prop : (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side) → isProp (Property A Side L k)
property-prop A Side L k = isPropΠ λ setA → isPropΠ λ sides → isPropΠ λ signs → isPropΠ λ decide
  → isPropΠ λ next → isPropΠ λ free → isPropΠ λ period → isPropΠ λ ci
  → isPropΠ λ fi → isPropΠ λ x → R.WithSigns.node-set A Side L k sides signs setA _ _
