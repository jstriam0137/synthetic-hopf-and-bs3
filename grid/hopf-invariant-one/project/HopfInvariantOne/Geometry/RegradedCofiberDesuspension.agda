{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RegradedCofiberDesuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.Susp.Base using (Susp∙)
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as C
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.IteratedModTwoSuspensionOrder as O

private
  H : Pointed₀ → ℕ → Type₀
  H X d = coHomRed d ℤ/2 X
  S : Pointed₀ → Pointed₀
  S X = Susp∙ (typ X)

natural : {X Y : Pointed₀} (r d : ℕ) (f : X →∙ Y) (u : H (L.suspendObject r Y) (suc (r + d))) →
  coHomFun∙ (suc d) f (O.lower r d Y u) ≡ O.lower r d X (coHomFun∙ (suc (r + d)) (L.suspendArrow r f) u)
natural zero d f u = refl
natural {X} {Y} (suc r) d f u = natural r d f (C.Suspension.down ℤ/2 (suc (r + d)) {A = L.suspendObject r Y} .fst u)
  ∙ cong (O.lower r d X) (C.Suspension.down-natural ℤ/2 (suc (r + d)) (L.suspendArrow r f) u)

private
  commute : (X : Pointed₀) {n m : ℕ} (p : n ≡ m) (u : H (S X) (suc m)) →
    C.Suspension.down ℤ/2 n {A = X} .fst (subst (H (S X)) (sym (cong suc p)) u)
    ≡ subst (H X) (sym p) (C.Suspension.down ℤ/2 m {A = X} .fst u)
  commute X {n} = J (λ m p → (u : H (S X) (suc m)) →
    C.Suspension.down ℤ/2 n {A = X} .fst (subst (H (S X)) (sym (cong suc p)) u)
    ≡ subst (H X) (sym p) (C.Suspension.down ℤ/2 m {A = X} .fst u))
    (λ u → cong (C.Suspension.down ℤ/2 n {A = X} .fst) (transportRefl u) ∙ sym (transportRefl _))
  step-degree : (r d : ℕ) → +-suc (suc r) d ≡ cong suc (+-suc r d)
  step-degree r d = Cubical.Data.Nat.isSetℕ _ _ _ _

agrees : (r d : ℕ) (X : Pointed₀) (u : H (L.suspendObject r X) (suc (r + d))) →
  M.desuspend r (suc d) X .fst (subst (H (L.suspendObject r X)) (sym (+-suc r d)) u) ≡ O.lower r d X u
agrees zero d X u = transportRefl u
agrees (suc r) d X u = cong (λ p → M.desuspend (suc r) (suc d) X .fst (subst (H (S Y)) (sym p) u)) (step-degree r d)
  ∙ cong (M.desuspend r (suc d) X .fst) (commute Y (+-suc r d) u) ∙ agrees r d X (C.Suspension.down ℤ/2 (suc (r + d)) {A = Y} .fst u)
  where Y = L.suspendObject r X
