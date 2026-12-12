{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.SphericalTranslationHopf where

-- One sphere/join assembly in every natural dimension, including zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base
open import Cubical.HITs.Sn.Properties using (IsoSucSphereSusp)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp
open import Cubical.HITs.Join
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as Trunc
import Hopf.Homotopy.TranslationHopf as Core

module Construction (n : ℕ) (A : Pointed₀)
  (mul : typ A → typ A → typ A)
  (leftTranslations : (x : typ A) → isEquiv (mul x))
  (rightTranslations : (x : typ A) → isEquiv (λ y → mul y x))
  (sphere : typ A ≃ S₊ n) where

  module H = Core.Invertible A mul leftTranslations rightTranslations
  baseEquiv : Susp (typ A) ≃ S₊ (suc n)
  baseEquiv = isoToEquiv (compIso (congSuspIso (equivToIso sphere))
    (invIso (IsoSucSphereSusp n)))
  family : S₊ (suc n) → Type₀
  family b = H.family (invEq baseEquiv b)
  joinEquiv : join (typ A) (typ A) ≃ S₊ (suc (n + n))
  joinEquiv = compEquiv
    (isoToEquiv (Iso→joinIso (equivToIso sphere) (equivToIso sphere)))
    (isoToEquiv (IsoSphereJoin n n))
  totalEquiv : Σ (S₊ (suc n)) family ≃ S₊ (suc (n + n))
  totalEquiv = compEquiv (Σ-cong-equiv-fst {B = H.family} (invEquiv baseEquiv))
    (compEquiv H.total-space-equiv joinEquiv)
  projection : S₊ (suc (n + n)) → S₊ (suc n)
  projection = fst ∘ invEq totalEquiv
  projectionTotal : (z : Σ (S₊ (suc n)) family) →
    projection (equivFun totalEquiv z) ≡ fst z
  projectionTotal z = cong fst (retEq totalEquiv z)
  fiberChart : (b : S₊ (suc n)) → fiber projection b ≃ family b
  fiberChart b = compEquiv
    (Σ-cong-equiv-fst {B = λ z → fst z ≡ b} (invEquiv totalEquiv))
    (invEquiv (fiberProjEquiv (S₊ (suc n)) family b))
  familyMerely : (b : S₊ (suc n)) → ∥ family b ≃ S₊ n ∥₁
  familyMerely b = onSusp (invEq baseEquiv b)
    where
    onSusp : (z : Susp (typ A)) → ∥ H.family z ≃ S₊ n ∥₁
    onSusp = suspToPropElim (pt A) (λ _ → squash₁) ∣ sphere ∣₁
  fibersMerely : (b : S₊ (suc n)) → ∥ fiber projection b ≃ S₊ n ∥₁
  fibersMerely b = Trunc.rec squash₁
    (λ e → ∣ compEquiv (fiberChart b) e ∣₁) (familyMerely b)

-- A closed real control. The finite-carrier readback is a separate task;
-- this control does not claim to discharge it.
import Hopf.Homotopy.RealSign as Sign
module Real = Construction 0 (S₊∙ 0) Sign.real-multiply
  Sign.real-left-translations Sign.real-right-translations (idEquiv _)

realHopf : S₊ 1 → S₊ 1
realHopf = Real.projection
realTotal : Σ (S₊ 1) Real.family ≃ S₊ 1
realTotal = Real.totalEquiv
