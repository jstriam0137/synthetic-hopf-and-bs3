{-# OPTIONS --safe --cubical --guardedness #-}
module BrunerieDiagnostic.CircleControl where

-- A closed, inexpensive control for the generic uniform integration.
-- This supplies standard circle rotation to the SAME PositiveHopf
-- consumer.  It does not import or rebuild the finite-carrier factory.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.S1 using (S¹; base; _·_; rotIsEquiv)
open import Cubical.Homotopy.HSpace using (HSpace; S1-HSpace)
import BrunerieDiagnostic.UniformBrunerie as UniformBrunerie

right-translation-at-base : isEquiv (λ x → x · base)
right-translation-at-base =
  subst isEquiv (sym (funExt (HSpace.μᵣ S1-HSpace))) (idIsEquiv S¹)

module Circle = UniformBrunerie.Construction
  base _·_ (rotIsEquiv base) right-translation-at-base

closed-uniform-Brunerie-number-is-two : Circle.uniform-Brunerie-number ≡ 2
closed-uniform-Brunerie-number-is-two = Circle.uniform-Brunerie-number-is-two
