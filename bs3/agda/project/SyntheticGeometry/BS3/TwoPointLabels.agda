{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.TwoPointLabels where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; notIsEquiv)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT

pair-map : {A : Type} → A → A → Bool → A
pair-map x y false = x
pair-map x y true = y

bool-pair-is-equiv : (x y : Bool) → ¬ (y ≡ x) → isEquiv (pair-map x y)
bool-pair-is-equiv false false ne = Empty.rec (ne refl)
bool-pair-is-equiv true true ne = Empty.rec (ne refl)
bool-pair-is-equiv false true ne = snd (isoToEquiv (iso (pair-map false true) (pair-map false true)
  (λ { false → refl ; true → refl }) (λ { false → refl ; true → refl })))
bool-pair-is-equiv true false ne = snd (isoToEquiv (iso (pair-map true false) (pair-map true false)
  (λ { false → refl ; true → refl }) (λ { false → refl ; true → refl })))

normalized-pair : {A : Type} → A ≃ Bool → (x y : A) → ¬ (y ≡ x) → isEquiv (pair-map x y)
normalized-pair = EquivJ (λ A e → (x y : A) → ¬ (y ≡ x) → isEquiv (pair-map x y)) bool-pair-is-equiv

abstract
  pair-is-equiv : {A : Type} → PT.∥ A ≃ Bool ∥₁ → (x y : A) → ¬ (y ≡ x) → isEquiv (pair-map x y)
  pair-is-equiv shape x y ne = PT.rec (isPropIsEquiv (pair-map x y)) (λ e → normalized-pair e x y ne) shape

pair-equiv : {A : Type} → PT.∥ A ≃ Bool ∥₁ → (x y : A) → ¬ (y ≡ x) → Bool ≃ A
pair-equiv shape x y ne = pair-map x y , pair-is-equiv shape x y ne
