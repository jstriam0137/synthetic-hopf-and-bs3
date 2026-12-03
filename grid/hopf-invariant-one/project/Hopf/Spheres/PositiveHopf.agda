{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.PositiveHopf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as Trunc
open import Hopf.Spheres.Index
open import Hopf.Homotopy.SphericalHopfFromTranslations using (positiveSpherePaths)
import Hopf.Homotopy.NormalizedHopf as N

module Construction (a : PositiveCase) (e : Sphere (positive-case a))
  (raw : Sphere (positive-case a) → Sphere (positive-case a) → Sphere (positive-case a))
  (leftAtUnit : isEquiv (raw e)) (rightAtUnit : isEquiv (λ x → raw x e)) where
  A : Pointed₀
  A = Sphere (positive-case a) , e
  shifted = pathToEquiv (cong S₊ (positive-dimension a))
  reachable : (x : typ A) → ∥ e ≡ x ∥₁
  reachable x = Trunc.rec squash₁ (λ h → ∣ sym (retEq shifted e) ∙ cong (invEq shifted) h ∙ retEq shifted x ∣₁)
    (positiveSpherePaths (seed-index a) (equivFun shifted e) (equivFun shifted x))
  left : (x : typ A) → isEquiv (raw x)
  left x = Trunc.rec (isPropIsEquiv (raw x)) (λ h → subst (λ z → isEquiv (raw z)) h leftAtUnit) (reachable x)
  right : (y : typ A) → isEquiv (λ x → raw x y)
  right y = Trunc.rec (isPropIsEquiv (λ x → raw x y))
    (λ h → subst (λ z → isEquiv (λ x → raw x z)) h rightAtUnit) (reachable y)
  module Endpoint = N.Construction (sphere-dimension (positive-case a)) A raw left right (idEquiv (typ A))
  open Endpoint public
