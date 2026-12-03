{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.SphericalHopfFromTranslations where

-- The checked final consumer of the actual raw multiplication and its
-- two unit-translation equivalences. This module does not assert that
-- the still separately constructed finite factory has supplied them.
-- The unit point may be the actual chart pole; no basepoint identification
-- or chosen trivialization of every fibre is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; isConnectedPathSⁿ)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as Trunc
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Homotopy.HSpace using (HSpace)
open import Hopf.Spheres.Index
import Hopf.Homotopy.HSpaceNormalization as Normalize
import Hopf.Homotopy.SphericalHopfTransport as Hopf

positiveSpherePaths : (n : ℕ) (x y : S₊ (suc n)) → ∥ x ≡ y ∥₁
positiveSpherePaths n x y = Iso.inv propTruncTrunc1Iso
  (fst (isConnectedSubtr' n 1 (isConnectedPathSⁿ n x y)))

module Construction (a : PositiveCase)
  (e : Sphere (positive-case a))
  (raw : Sphere (positive-case a) → Sphere (positive-case a) → Sphere (positive-case a))
  (leftTranslation : isEquiv (raw e))
  (rightTranslation : isEquiv (λ x → raw x e)) where

  A : Pointed₀
  A = Sphere (positive-case a) , e

  module N = Normalize.FromTranslations A raw leftTranslation rightTranslation
  open N public using (hspace; multiply; normalizedMultiplicationFormula; corner)

  sourceSphere : typ A ≃ S₊ (suc (seed-index a))
  sourceSphere = pathToEquiv (cong S₊ (positive-dimension a))

  connected : (x y : typ A) → ∥ x ≡ y ∥₁
  connected x y = Trunc.rec squash₁
    (λ p → ∣ sym (retEq sourceSphere x)
      ∙ cong (invEq sourceSphere) p ∙ retEq sourceSphere y ∣₁)
    (positiveSpherePaths (seed-index a)
      (equivFun sourceSphere x) (equivFun sourceSphere y))

  module Fibration = Hopf.Transport (seed-index a) A
    (HSpace.μ hspace) (HSpace.μₗ hspace) (HSpace.μᵣ hspace)
    connected sourceSphere
  open Fibration public
