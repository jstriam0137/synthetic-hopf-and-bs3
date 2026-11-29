{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.Classes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.MayerVietorisNull as MV

private
  variable
    ℓX ℓY ℓZ ℓJ ℓU ℓV ℓL ℓT : Level

Classes : Type ℓX → Type ℓY → Type (ℓ-max ℓX ℓY)
Classes X Y = ST.∥ (X → Y) ∥₂

pull : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  → (X → Y) → Classes Y Z → Classes X Z
pull p = ST.map (λ f x → f (p x))

zero : {X : Type ℓX} (Z : Pointed ℓZ) → Classes X (typ Z)
zero Z = ST.∣ (λ _ → pt Z) ∣₂

represented : {X : Type ℓX} {Y : Type ℓY} (a : Classes X Y)
  → PT.∥ (Σ[ f ∈ (X → Y) ] a ≡ ST.∣ f ∣₂) ∥₁
represented = ST.elim (λ _ → isProp→isSet PT.squash₁)
  (λ f → PT.∣ (f , refl) ∣₁)

class-path : {X : Type ℓX} {Y : Type ℓY} {f g : X → Y}
  → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂ → PT.∥ f ≡ g ∥₁
class-path = Iso.fun ST.PathIdTrunc₀Iso

module Diagram {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV}
  {L : Type ℓL} {T : Type ℓT} (u : J → U) (v : J → V)
  (l : P.Pushout u v → L) (r : P.Pushout u v → T) where

  ClassKernel : (Z : Pointed ℓZ)
    → Type (ℓ-max ℓU (ℓ-max ℓV (ℓ-max ℓL (ℓ-max ℓT ℓZ))))
  ClassKernel Z = (a : Classes L (typ Z)) (b : Classes T (typ Z))
    → pull (λ x → l (P.inl x)) a ≡ pull (λ x → r (P.inl x)) b
    → pull (λ y → l (P.inr y)) a ≡ pull (λ y → r (P.inr y)) b
    → (a ≡ zero Z) × (b ≡ zero Z)

  null-legs : (base : P.Pushout u v) (Z : Pointed ℓZ)
    → ClassKernel Z → MV.Tests.NullRestrictions l r base (typ Z)
  null-legs base Z kernel f g = PT.rec PT.squash₁ build
    where
    build : ((x : P.Pushout u v) → f (l x) ≡ g (r x))
      → PT.∥ (((x : L) → f (l base) ≡ f x)
           × ((y : T) → g (r base) ≡ g y)) ∥₁
    build h = PT.rec PT.squash₁
      (λ p → PT.map (λ q → (λ x → cong (λ a → a (l base)) p
            ∙ sym (cong (λ a → a x) p))
          , (λ y → cong (λ a → a (r base)) q
            ∙ sym (cong (λ a → a y) q)))
        (class-path (snd zeros)))
      (class-path (fst zeros))
      where
      zeros : (ST.∣ f ∣₂ ≡ zero Z) × (ST.∣ g ∣₂ ≡ zero Z)
      zeros = kernel ST.∣ f ∣₂ ST.∣ g ∣₂
        (cong ST.∣_∣₂ (funExt (λ x → h (P.inl x))))
        (cong ST.∣_∣₂ (funExt (λ y → h (P.inr y))))

transport-null : {O : Type ℓJ} {L : Type ℓL} {T : Type ℓT}
  {X : Type ℓX} {Y : Type ℓY} (l : O → L) (r : O → T)
  (base : O) (e : X ≃ Y)
  → MV.Tests.NullRestrictions l r base Y
  → MV.Tests.NullRestrictions l r base X
transport-null l r base e null f g h = PT.map
  (λ (p , q) → (λ x → invEq (congEquiv e) (p x))
    , (λ y → invEq (congEquiv e) (q y)))
  (null (λ x → fst e (f x)) (λ y → fst e (g y))
    (PT.map (λ k x → cong (fst e) (k x)) h))
