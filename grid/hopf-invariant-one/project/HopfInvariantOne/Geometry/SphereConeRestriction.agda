{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereConeRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isMono; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module At (k a : ℕ) (off : ¬ (suc k ≡ suc a)) (f : S₊∙ (suc a) →∙ S₊∙ (2 + k)) where
  module L = LES.Sequence f ℤ/2 (suc k)

  kernel-zero : isInjective L.E⁺.quotient-pullback
  kernel-zero x p = PT.rec (ST.squash₂ _ _)
    (λ { (y , image) → sym image ∙ cong (L.connecting .fst) (Sphere.Initial.other-degree a k off y)
      ∙ IsGroupHom.pres1 (L.connecting .snd) }) (L.kernel-quotient-image-connecting x p)

  unique-extension : isMono L.E⁺.quotient-pullback
  unique-extension = isInjective→isMono L.E⁺.quotient-pullback kernel-zero
