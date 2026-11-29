{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.JoinSuspensionCoordinate where

-- The original join-to-suspension convention: true is north, false and
-- every right vertex are south.  The true edge is the meridian.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function hiding (flip)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; not; notIso)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S

module Coordinate {ℓ : Level} (A : Type ℓ) where
  collapse : J.join Bool A → S.Susp A
  collapse (J.inl true) = S.north
  collapse (J.inl false) = S.south
  collapse (J.inr a) = S.south
  collapse (J.push true a i) = S.merid a i
  collapse (J.push false a i) = S.south

  private
    raw : J.join Bool A ≃ S.Susp A
    raw = isoToEquiv (compIso (J.Iso→joinIso notIso idIso)
      (compIso J.join-comm (compIso (invIso S.Susp-iso-joinBool) S.invSuspIso)))
    same : (x : J.join Bool A) → raw .fst x ≡ collapse x
    same (J.inl true) = refl
    same (J.inl false) = refl
    same (J.inr a) = refl
    same (J.push true a i) = refl
    same (J.push false a i) = refl
  equivalence : J.join Bool A ≃ S.Susp A
  equivalence = collapse , subst isEquiv (funExt same) (raw .snd)

  flip : (x : J.join Bool A)
    → collapse (J.join→ not (λ a → a) x) ≡ S.invSusp (collapse x)
  flip (J.inl true) = refl
  flip (J.inl false) = refl
  flip (J.inr a) = sym (S.merid a)
  flip (J.push true a i) j = S.merid a (~ (i ∧ j))
  flip (J.push false a i) j = S.merid a (i ∧ ~ j)

natural : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) (x : J.join Bool A)
  → Coordinate.collapse B (J.join→ (λ b → b) f x)
    ≡ S.suspFun f (Coordinate.collapse A x)
natural f (J.inl true) = refl
natural f (J.inl false) = refl
natural f (J.inr a) = refl
natural f (J.push true a i) = refl
natural f (J.push false a i) = refl

inversion-natural : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) (x : S.Susp A)
  → S.suspFun f (S.invSusp x) ≡ S.invSusp (S.suspFun f x)
inversion-natural f S.north = refl
inversion-natural f S.south = refl
inversion-natural f (S.merid a i) = refl
