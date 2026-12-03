{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.SevenSphereHSpaceBasepoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.HSpace using (HSpace; LeftInvHSpace)

-- The octonionic construction chooses a unit from its chart. Left
-- translation carries this unit to the conventional basepoint of S⁷.
at-standard-point : (e : S₊ 7) → HSpace (S₊ 7 , e) → HSpace (S₊∙ 7)
at-standard-point e h = subst HSpace (LeftInvHSpace.isHomogeneousHSp inv (ptSn 7)) h
  where
  open HSpace h
  at-unit : isEquiv (μ e)
  at-unit = subst isEquiv (sym (funExt μₗ)) (idIsEquiv (S₊ 7))
  inv : LeftInvHSpace h
  LeftInvHSpace.μ-equiv inv x = T.rec (isPropIsEquiv (μ x))
    (λ path → subst (λ y → isEquiv (μ y)) path at-unit)
    (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) e x .fst)
