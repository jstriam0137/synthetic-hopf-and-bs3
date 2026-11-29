{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SquareLabels where

-- The four functions on a two-point type are the two permutations and
-- the two constants.  The swap is the already constructed canonical swap.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function hiding (flip)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.TwoPointLabels as Pair

module Labels (Z : Type) (shape : PT.∥ Z ≃ Bool ∥₁) where
  module Swap = Two.Swap Z shape using (flip; involution; different)
  flip : Bool → Z → Z
  flip true x = x
  flip false x = Swap.flip x
  flip-square : (b : Bool) (x : Z) → flip b (flip b x) ≡ x
  flip-square true x = refl
  flip-square false x = Swap.involution x
  label : Bool ⊎ Z → Z → Z
  label (inl b) = flip b
  label (inr x) _ = x
  root : (x : Z) → Bool ≃ Z
  root x = (λ b → flip b x) ,
    subst isEquiv (funExt λ { false → refl ; true → refl })
      (Pair.pair-is-equiv shape (Swap.flip x) x (Swap.different x))

private
  boolean-label : Bool ⊎ Bool → Bool → Bool
  boolean-label (inl true) x = x
  boolean-label (inl false) x = not x
  boolean-label (inr b) _ = b
  decode : Bool → Bool → Bool ⊎ Bool
  decode true true = inr true
  decode true false = inl true
  decode false true = inl false
  decode false false = inr false
  decode-true : (a b : Bool) → boolean-label (decode a b) true ≡ a
  decode-true true true = refl
  decode-true true false = refl
  decode-true false true = refl
  decode-true false false = refl
  decode-false : (a b : Bool) → boolean-label (decode a b) false ≡ b
  decode-false true true = refl
  decode-false true false = refl
  decode-false false true = refl
  decode-false false false = refl
  decode-label : (z : Bool ⊎ Bool) → decode (boolean-label z true) (boolean-label z false) ≡ z
  decode-label (inl true) = refl
  decode-label (inl false) = refl
  decode-label (inr true) = refl
  decode-label (inr false) = refl
  boolean-equivalence : (Bool ⊎ Bool) ≃ (Bool → Bool)
  boolean-equivalence = isoToEquiv (iso boolean-label (λ f → decode (f true) (f false))
    (λ f → funExt λ { true → decode-true (f true) (f false) ; false → decode-false (f true) (f false) })
    decode-label)

  boolean-normalization : (shape : PT.∥ Bool ≃ Bool ∥₁) (z : Bool ⊎ Bool)
    → Labels.label Bool shape z ≡ boolean-label z
  boolean-normalization shape (inl true) = refl
  boolean-normalization shape (inl false) = funExt (Two.flip-bool shape)
  boolean-normalization shape (inr b) = refl

  boolean-is-equiv : (shape : PT.∥ Bool ≃ Bool ∥₁) → isEquiv (Labels.label Bool shape)
  boolean-is-equiv shape = subst isEquiv (sym (funExt (boolean-normalization shape))) (boolean-equivalence .snd)

  normalized : {Z : Type} → Z ≃ Bool → (shape : PT.∥ Z ≃ Bool ∥₁) → isEquiv (Labels.label Z shape)
  normalized = EquivJ (λ Z e → (shape : PT.∥ Z ≃ Bool ∥₁) → isEquiv (Labels.label Z shape)) boolean-is-equiv

label-equiv : (Z : Type) (shape : PT.∥ Z ≃ Bool ∥₁) → (Bool ⊎ Z) ≃ (Z → Z)
label-equiv Z shape = Labels.label Z shape , PT.rec (isPropIsEquiv (Labels.label Z shape))
  (λ e → normalized e shape) shape

module Flags (Z : Type) (shape : PT.∥ Z ≃ Bool ∥₁) where
  open Labels Z shape
  corner : Bool × Z → Z × Z
  corner (b , x) = flip b x , x
  corner-inverse : Z × Z → Bool × Z
  corner-inverse (y , x) = invEq (root x) y , x
  corner-section : (z : Z × Z) → corner (corner-inverse z) ≡ z
  corner-section (y , x) = ΣPathP (secEq (root x) y , refl)
  corner-retraction : (z : Bool × Z) → corner-inverse (corner z) ≡ z
  corner-retraction (b , x) = ΣPathP (retEq (root x) b , refl)
  corner-equiv : (Bool × Z) ≃ (Z × Z)
  corner-equiv = isoToEquiv (iso corner corner-inverse corner-section corner-retraction)

  edge : (Bool × Z) × Bool → (Bool ⊎ Z) × Z
  edge ((b , x) , true) = inl b , flip b x
  edge ((b , x) , false) = inr x , flip b x
  edge-inverse : (Bool ⊎ Z) × Z → (Bool × Z) × Bool
  edge-inverse (inl b , y) = (b , flip b y) , true
  edge-inverse (inr x , y) = corner-inverse (y , x) , false
  edge-section : (z : (Bool ⊎ Z) × Z) → edge (edge-inverse z) ≡ z
  edge-section (inl b , y) = ΣPathP (refl , flip-square b y)
  edge-section (inr x , y) = ΣPathP (refl , secEq (root x) y)
  edge-retraction : (z : (Bool × Z) × Bool) → edge-inverse (edge z) ≡ z
  edge-retraction ((b , x) , true) = cong (λ y → (b , y) , true) (flip-square b x)
  edge-retraction ((b , x) , false) = cong (λ z → z , false) (corner-retraction (b , x))
  edge-equiv : ((Bool × Z) × Bool) ≃ ((Bool ⊎ Z) × Z)
  edge-equiv = isoToEquiv (iso edge edge-inverse edge-section edge-retraction)
