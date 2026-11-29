{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.Index where

-- The common dimension and seed interface for the four normed-algebra
-- cases.  The interface does not assert that any seed has been supplied.
-- In particular, no octonionic instance is postulated here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.Homotopy.HSpace using (HSpace)

data AlgebraCase : Type₀ where
  real complex quaternionic octonionic : AlgebraCase

coordinate-dimension sphere-dimension : AlgebraCase → ℕ
coordinate-dimension real = 1
coordinate-dimension complex = 2
coordinate-dimension quaternionic = 4
coordinate-dimension octonionic = 8
sphere-dimension real = 0
sphere-dimension complex = 1
sphere-dimension quaternionic = 3
sphere-dimension octonionic = 7

dimension-successor : (a : AlgebraCase) →
  coordinate-dimension a ≡ suc (sphere-dimension a)
dimension-successor real = refl
dimension-successor complex = refl
dimension-successor quaternionic = refl
dimension-successor octonionic = refl

Sphere : AlgebraCase → Type₀
Sphere a = S₊ (sphere-dimension a)

Sphere∙ : AlgebraCase → Pointed₀
Sphere∙ a = S₊∙ (sphere-dimension a)

sphere-point : (a : AlgebraCase) → Sphere a
sphere-point a = ptSn (sphere-dimension a)

SphereHSpace : AlgebraCase → Type₀
SphereHSpace a = HSpace (Sphere∙ a)

-- A type of complete results, not a conditional inhabitant of it.
FourHSpaces : Type₀
FourHSpaces = (a : AlgebraCase) → SphereHSpace a

-- The positive-dimensional consumer has a different index from the
-- disconnected real case.  No connectedness assertion is made for S⁰.
data PositiveCase : Type₀ where
  complex⁺ quaternionic⁺ octonionic⁺ : PositiveCase

positive-case : PositiveCase → AlgebraCase
positive-case complex⁺ = complex
positive-case quaternionic⁺ = quaternionic
positive-case octonionic⁺ = octonionic

seed-index : PositiveCase → ℕ
seed-index complex⁺ = 0
seed-index quaternionic⁺ = 2
seed-index octonionic⁺ = 6

positive-dimension : (a : PositiveCase) →
  sphere-dimension (positive-case a) ≡ suc (seed-index a)
positive-dimension complex⁺ = refl
positive-dimension quaternionic⁺ = refl
positive-dimension octonionic⁺ = refl

-- The same actual product/axis data can be stated in all four dimensions.
-- The seed maps are fields outside any propositional truncation.
record SphericalSeed (a : AlgebraCase) : Type₁ where
  field
    Source : Type₀
    source-sphere : Source ≃ Sphere a
    source-point : Source
    source-multiply : Source → Source → Sphere a
    left-seed : isEquiv (source-multiply source-point)
    right-seed : isEquiv (λ x → source-multiply x source-point)

seed-from-hspace : (a : AlgebraCase) → SphereHSpace a → SphericalSeed a
seed-from-hspace a h = record
  { Source = Sphere a
  ; source-sphere = idEquiv (Sphere a)
  ; source-point = sphere-point a
  ; source-multiply = HSpace.μ h
  ; left-seed = subst isEquiv (sym (funExt (HSpace.μₗ h)))
      (idIsEquiv (Sphere a))
  ; right-seed = subst isEquiv (sym (funExt (HSpace.μᵣ h)))
      (idIsEquiv (Sphere a))
  }
