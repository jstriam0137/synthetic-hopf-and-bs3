{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M

equal-bit : {ℓ : Level} {A : Type ℓ} → Discrete A → A → A → Bool
equal-bit decide x y with decide x y
... | yes _ = true
... | no _ = false

module Mixed (A Side : Type) (L : A → Type) (side-of : (j : A) → L j → Side)
  (decide : Discrete Side) (next : A → A) where
  module Model = M.Model A Side L side-of
  open Model public using (Corner; Face; Dart; Polygon)
  corner : Dart → Corner
  corner ((f , m) , en , fn) = (m , (λ j → f (fst j))) , en
  face : Dart → Face
  face ((f , m) , en , fn) = f , fn
  bit : Dart → Bool
  bit ((f , m) , en , fn) = equal-bit decide (side-of m (f m)) (side-of (next m) (f (next m)))
  corner-map : Dart → Corner × Bool
  corner-map d = corner d , bit d
  face-map : Dart → Face × Bool
  face-map d = face d , bit d

Property : (A Side : Type) (L : A → Type) → ((j : A) → L j ≃ Side) → Type
Property A Side L k = (decide : Discrete Side) (next : A → A)
  → ((j : A) → ¬ (next j ≡ j)) → ((j : A) → next (next (next j)) ≡ j)
  → isEquiv (Mixed.corner-map A Side L (λ j → fst (k j)) decide next)
    × isEquiv (Mixed.face-map A Side L (λ j → fst (k j)) decide next)
property-prop : (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  → isProp (Property A Side L k)
property-prop A Side L k = isPropΠ4 λ _ _ _ _ → isProp× (isPropIsEquiv _) (isPropIsEquiv _)
