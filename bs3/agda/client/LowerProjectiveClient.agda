{-# OPTIONS --safe --cubical --guardedness #-}
module LowerProjectiveClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma
open import Cubical.HITs.RPn.Base using (2-EltType₀; Bool*)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.ZCohomology.GroupStructure using (coHomFun)
import RankOne.CircleDelooping as C
import RankOne.Generator as Gen
import LowerProjectiveTowers as Tower
import LowerLineComparisons as Compare
import LowerCayleyDickson as Double
import IteratedLowerDouble as Twice
import SyntheticGeometry.BS3.Selected.HopfStage as Stage

module R = Tower.Real.Stage
module K = Tower.Complex.Stage

real-spheres : (n : ℕ) → R.Total n ≃ S₊ n
real-spheres = Tower.real-total

complex-spheres : (n : ℕ) → K.Total n ≃ S₊ (suc (n · 2))
complex-spheres = Tower.complex-total

real-delooping : (R.HP∞ , R.into-infinity 0 (Bool* , refl)) ≃∙ (2-EltType₀ , Bool*)
real-delooping = Tower.real-limit

complex-delooping : (K.HP∞ , K.into-infinity 0 (C.point , refl)) ≃∙ (C.BU₁ , C.point)
complex-delooping = Tower.complex-limit

real-line : (z : R.HP 1) → R.principal 1 z ≃ Compare.sign-classifier (Compare.real-base .fst z) .fst
real-line = Compare.real-cover

complex-line : (z : K.HP 1) → K.principal 1 z ≃ Double.H.Family (Compare.complex-base .fst z)
complex-line = Compare.complex-cover

complex-square : (x : S₊ 3) → Double.projection (Compare.complex-source .fst x) ≡ Compare.complex-projection x
complex-square = Compare.complex-over-base

signed-first-stage : Gen.number (coHomFun 2 (λ x → K.classifier 1 (invEq Compare.complex-base x)) C.first-Chern) ≡ pos 1
signed-first-stage = Compare.complex-first-Chern

signed-double : Gen.number (coHomFun 2 Double.Clutch.classifying-map C.first-Chern) ≡ pos 1
signed-double = Double.first-Chern-number

quaternion-square : (x : S₊ 7) → Twice.projection (Twice.source-coordinate .fst x) ≡ Stage.quaternionic-hopf-map .fst x
quaternion-square = Twice.over-base
