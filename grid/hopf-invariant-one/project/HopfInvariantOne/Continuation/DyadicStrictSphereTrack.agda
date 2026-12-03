{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.DyadicStrictSphereTrack where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorCoassociativity as Degree
import HopfInvariantOne.Continuation.SphericalStrictLiftRegrade as Lift

-- A predicate on the chosen spherical representative follows exactly
-- the transport used in DyadicMilnorRightLift.FromLift.
module At (tower : TowerSix ℓ-zero) (b j : ℕ) where
  private
    module S = Lift.At tower using (Cycles; Lift; module Fields; module Along)
    X = PointedArrow.Cofiber (TowerSix.i₁ tower)
    r = CF.twoPower j
    t = MP.twoPower j
    radius = sym (Degree.twoPower-agrees j)
    index : ℕ → ℕ
    index z = 2 + (b + z)
    q = cong index radius
  module From (x : S.Cycles (index r)) (σ : S.Lift (index r) x) where
    private
      module D = S.Along q x σ
      x-path : PathP (λ i → S.Cycles (q i)) x D.aligned
      x-path = subst-filler S.Cycles q x
    module Original = S.Fields (index r) x σ using (sphere; represents)
    module Chosen = S.Fields (index t) D.aligned D.moved using (sphere; represents)
    abstract
      carry : ∀ {ℓ} (P : (z : ℕ) → (S₊∙ (7 + (b + z)) →∙ X) → Type ℓ) →
        P r Original.sphere → P t Chosen.sphere
      carry P = transport (λ i → P (radius i) (S.Fields.sphere (q i) (x-path i) (D.track i)))
