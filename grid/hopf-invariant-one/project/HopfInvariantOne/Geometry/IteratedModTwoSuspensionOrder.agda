{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedModTwoSuspensionOrder where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as Map
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedSuspensionOrder as O
import HopfInvariantOne.Geometry.ConnectingSuspensionOrder as Order
import HopfInvariantOne.Geometry.ModTwoSuspensionOrder as Step
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as C
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Fun

private
  S : Pointed₀ → Pointed₀
  S X = Susp∙ (typ X)
  H : ℕ → Pointed₀ → Type₀
  H d X = coHomRed d ℤ/2 X

lower : (r d : ℕ) (X : Pointed₀) → H (suc (r + d)) (L.suspendObject r X) → H (suc d) X
lower zero d X u = u
lower (suc r) d X u = lower r d X (C.Suspension.down ℤ/2 (suc (r + d)) {A = L.suspendObject r X} .fst u)

normalize : (r d : ℕ) (X : Pointed₀) (u : H (suc (r + d)) (S (L.suspendObject r X))) →
  lower r d (S X) (coHomFun∙ (suc (r + d)) (O.order r X) u)
  ≡ C.Suspension.up ℤ/2 d {A = X} .fst (Map.desuspend r d X .fst (C.Suspension.down ℤ/2 (r + d) {A = L.suspendObject r X} .fst u))
normalize zero d X u = Fun.Functor.identity ℤ/2 (suc d) (S X) u ∙ sym (C.Suspension.up-down ℤ/2 d {A = X} u)
normalize (suc r) d X u = cong (λ h → lower r d (S X) (C.Suspension.down ℤ/2 (suc n) {A = L.suspendObject r (S X)} .fst h))
    (sym (Fun.Functor.compose ℤ/2 (2 + n) sf change u) ∙ cong (coHomFun∙ (2 + n) sf) (Step.At.on-class Y n u))
  ∙ cong (lower r d (S X)) (sym (C.Suspension.down-natural ℤ/2 (suc n) f u))
  ∙ normalize r d X (C.Suspension.down ℤ/2 (suc n) {A = S Y} .fst u)
  where
  n = r + d
  Y = L.suspendObject r X
  f = O.order r X
  sf = suspFun∙ (f .fst)
  change = Order.Order.change Y
