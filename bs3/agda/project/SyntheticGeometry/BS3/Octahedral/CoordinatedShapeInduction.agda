{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.CoordinatedShapeInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S

-- Induction on the axis shape, pole shape, and the complete family of
-- sign-to-pole equivalences.  All three transports are fibrant univalence.
module Coordinated {ℓQ : Level}
  (Q : (A Side : Type) (L : A → Type) → ((j : A) → L j ≃ Side) → Type ℓQ)
  (base : Q S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool)) where

  Labelled : Type₁
  Labelled = Σ[ L ∈ (S.Axis → Type) ] ((j : S.Axis) → L j ≃ Bool)

  labels-path : (L : S.Axis → Type) (k : (j : S.Axis) → L j ≃ Bool)
    → Path Labelled ((λ _ → Bool) , (λ _ → idEquiv Bool)) (L , k)
  labels-path L k i = (λ j → fst (contrSinglEquiv (k j) i)) ,
    (λ j → snd (contrSinglEquiv (k j) i))

  labels : (L : S.Axis → Type) (k : (j : S.Axis) → L j ≃ Bool) → Q S.Axis Bool L k
  labels L k = subst (λ w → Q S.Axis Bool (fst w) (snd w)) (labels-path L k) base

  normalize-side : {Side : Type} → Side ≃ Bool → (L : S.Axis → Type)
    → (k : (j : S.Axis) → L j ≃ Side) → Q S.Axis Side L k
  normalize-side = EquivJ
    (λ Side e → (L : S.Axis → Type) → (k : (j : S.Axis) → L j ≃ Side) → Q S.Axis Side L k) labels

  normalize-axis : {A : Type} → A ≃ S.Axis → (Side : Type) → Side ≃ Bool
    → (L : A → Type) → (k : (j : A) → L j ≃ Side) → Q A Side L k
  normalize-axis = EquivJ
    (λ A e → (Side : Type) → Side ≃ Bool → (L : A → Type)
      → (k : (j : A) → L j ≃ Side) → Q A Side L k)
    (λ Side e L k → normalize-side e L k)

  merely : ((A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side) → isProp (Q A Side L k))
    → {A Side : Type} (L : A → Type) (k : (j : A) → L j ≃ Side)
    → PT.∥ A ≃ S.Axis ∥₁ → PT.∥ Side ≃ Bool ∥₁ → Q A Side L k
  merely prop {A} {Side} L k shapes sides = PT.rec (prop A Side L k)
    (λ e → PT.rec (prop A Side L k) (λ b → normalize-axis e Side b L k) sides) shapes
