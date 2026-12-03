{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.DyadicSphericalLiftExists where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+-≤; ≤-refl)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Continuation.CanonicalFactorGhosts as Ghosts
import HopfInvariantOne.Continuation.SphericalStrictLiftRegrade as Lift

module At (b w : ℕ) (fits : w ≤ suc b) (t : Canonical.Factor.Continuation (suc b) w fits)
  (s : ℕ) (within : s ≤ w) where
  private
    tower : Six.Window.SphereTower (suc b) w fits
    tower = Tower.Window.At.first (suc b) w fits 5 , t
    module S = Six.Window.Selected (suc b) w fits tower
    module E = Real.SixLayerRealization S.actual
    module T = TowerSix E.earlyTower
    module L = Lift.At E.earlyTower
    module G = Ghosts.At (suc b) w fits t
    n = 2 + (b + s)
    module Z = Shift.Window.Differential E.earlyTower n
    module P = Reps.At {ℓ-zero} (3 + n)
    ghost = G.clear 2 (3 , refl) (4 + n)
      (≤-+-≤ (≤-refl {m = 6}) (≤-+-≤ (≤-refl {m = b}) within))
  module On (x : L.Cycles n) where
    private
      X = PointedArrow.Cofiber T.i₁
      image = D.relative-to-cofiber (2 + n) T.i₁ .fst (x .fst)
    module AtSphere (y : S₊∙ (5 + n) →∙ X) (rep : P.cl y ≡ image) where
      at-stage : Z.CycleLift x → L.Lift n x
      at-stage (stage , projected) = stage , sym projected , ghost , y , rep
      choose-on : PT.∥ Z.CycleLift x ∥₁
      choose-on = Z.lift-exists x
    abstract
      choose : PT.∥ L.Lift n x ∥₁
      choose = PT.rec PT.squash₁ (λ { (y , rep) → PT.map (AtSphere.at-stage y rep) (Z.lift-exists x) })
        (P.representative X image)
