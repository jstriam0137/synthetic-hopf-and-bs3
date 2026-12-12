{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module QuaternionicBoundaryStable where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; const∙)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
open import Cubical.Foundations.Equiv using (isEquiv; _≃_; propBiimpl→Equiv)
open import Cubical.Data.Int using (pos; abs→⊎)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import QuaternionicGeneration as Reduction
import QuaternionicHopfInvariant as Invariant
open import StableHopfMultiple using (module ExactColumn)

module Construction (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
  (l : isEquiv (raw e)) (r : isEquiv (λ x → raw x e)) where
  private
    module Actual = Reduction.Construction e raw l r
    module Q = Actual.Q
    module W = Actual.W
    module H = Invariant.Construction e raw l r
    F = Q.LES.fib
    G = π'Gr 5 F
    boundary : fst G
    boundary = fst Q.connecting7 W.square
    module C = ExactColumn G Q.degree-to-hopf Q.connecting7
      Q.integer-exact-at-pi7S4 Q.hopf-class Q.degree-one-is-hopf

  projection-unit : C.UnitInvariant
  projection-unit = abs→⊎ _ 1 H.projection-invariant-unit

  StableZero : Type₀
  StableZero = (pos 24 ℤ[ W.GΣ ]· Q.suspended-hopf-class) ≡ 1π' 8 {A = S₊∙ 5}

  TwelveZero : Type₀
  TwelveZero = (pos 12 ℤ[ G ]· boundary) ≡ 1π' 6 {A = F}

  stable→boundary : StableZero → TwelveZero
  stable→boundary = C.stable→boundary projection-unit

  boundary→stable : TwelveZero → StableZero
  boundary→stable = C.boundary→stable projection-unit

  boundary≃stable : TwelveZero ≃ StableZero
  boundary≃stable = propBiimpl→Equiv (ST.squash₂ _ _) (ST.squash₂ _ _)
    boundary→stable stable→boundary

  suspended-projection : S₊∙ 8 →∙ S₊∙ 5
  suspended-projection = suspMap 6 Q.projection-pointed

  StableNull : Type₀
  StableNull = PT.∥ pinchMultiple 24 suspended-projection ≡ const∙ (S₊∙ 8) (S₊∙ 5) ∥₁

  stable→null : StableZero → StableNull
  stable→null p = Iso.fun ST.PathIdTrunc₀Iso
    (sym (pinchMultiple-class 7 24 suspended-projection) ∙ p)

  null→stable : StableNull → StableZero
  null→stable h = pinchMultiple-class 7 24 suspended-projection
    ∙ Iso.inv ST.PathIdTrunc₀Iso h

  boundary≃null : TwelveZero ≃ StableNull
  boundary≃null = propBiimpl→Equiv (ST.squash₂ _ _) PT.squash₁
    (λ p → stable→null (boundary→stable p)) (λ h → stable→boundary (null→stable h))
