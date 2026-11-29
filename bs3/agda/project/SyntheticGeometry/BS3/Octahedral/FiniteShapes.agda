{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.FiniteShapes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates

axis-discrete : Discrete S.Axis
axis-discrete S.x₀ S.x₀ = yes refl
axis-discrete S.x₀ S.x₁ = no neq₀₁
axis-discrete S.x₀ S.x₂ = no neq₀₂
axis-discrete S.x₁ S.x₀ = no neq₁₀
axis-discrete S.x₁ S.x₁ = yes refl
axis-discrete S.x₁ S.x₂ = no neq₁₂
axis-discrete S.x₂ S.x₀ = no neq₂₀
axis-discrete S.x₂ S.x₁ = no neq₂₁
axis-discrete S.x₂ S.x₂ = yes refl

swap : S.Axis → S.Axis → S.Axis
swap S.x₀ j = j
swap S.x₁ S.x₀ = S.x₁
swap S.x₁ S.x₁ = S.x₀
swap S.x₁ S.x₂ = S.x₂
swap S.x₂ S.x₀ = S.x₂
swap S.x₂ S.x₁ = S.x₁
swap S.x₂ S.x₂ = S.x₀

swap-involution : (i j : S.Axis) → swap i (swap i j) ≡ j
swap-involution S.x₀ j = refl
swap-involution S.x₁ S.x₀ = refl
swap-involution S.x₁ S.x₁ = refl
swap-involution S.x₁ S.x₂ = refl
swap-involution S.x₂ S.x₀ = refl
swap-involution S.x₂ S.x₁ = refl
swap-involution S.x₂ S.x₂ = refl

swap-equiv : S.Axis → S.Axis ≃ S.Axis
swap-equiv i = isoToEquiv (iso (swap i) (swap i) (swap-involution i) (swap-involution i))

swap-chosen : (i : S.Axis) → swap i i ≡ S.x₀
swap-chosen S.x₀ = refl
swap-chosen S.x₁ = refl
swap-chosen S.x₂ = refl

module _ {ℓ : Level} {I : Type ℓ} where
  shape-discrete : PT.∥ I ≃ S.Axis ∥₁ → Discrete I
  shape-discrete = PT.rec isPropDiscrete (λ e → EquivPresDiscrete (invEquiv e) axis-discrete)

  shape-inhabited : PT.∥ I ≃ S.Axis ∥₁ → PT.∥ I ∥₁
  shape-inhabited = PT.map (λ e → invEq e S.x₀)

  other-from-shape : (e : I ≃ S.Axis) (m : I) → S.OtherAxis I m
  other-from-shape e m = invEq e (fst j) , λ p → snd j (sym (secEq e (fst j)) ∙ cong (fst e) p)
    where j = other (fst e m) false

  others-inhabited : PT.∥ I ≃ S.Axis ∥₁ → (m : I) → PT.∥ S.OtherAxis I m ∥₁
  others-inhabited h m = PT.map (λ e → other-from-shape e m) h

  joint-labels : (L : I → Type ℓ) → PT.∥ I ≃ S.Axis ∥₁
    → ((i : I) → PT.∥ L i ≃ Bool ∥₁) → PT.∥ ((i : I) → L i ≃ Bool) ∥₁
  joint-labels L shapes local = PT.rec PT.squash₁ build shapes
    where
    build : (e : I ≃ S.Axis) → PT.∥ ((i : I) → L i ≃ Bool) ∥₁
    build e = PT.rec PT.squash₁ (λ e₀ →
      PT.rec PT.squash₁ (λ e₁ →
        PT.rec PT.squash₁ (λ e₂ → PT.∣ assemble e₀ e₁ e₂ ∣₁)
          (local (invEq e S.x₂))) (local (invEq e S.x₁))) (local (invEq e S.x₀))
      where
      assemble : L (invEq e S.x₀) ≃ Bool → L (invEq e S.x₁) ≃ Bool → L (invEq e S.x₂) ≃ Bool
        → (i : I) → L i ≃ Bool
      assemble e₀ e₁ e₂ i = subst (λ j → L j ≃ Bool) (retEq e i) (cases (fst e i))
        where
        cases : (j : S.Axis) → L (invEq e j) ≃ Bool
        cases S.x₀ = e₀
        cases S.x₁ = e₁
        cases S.x₂ = e₂
