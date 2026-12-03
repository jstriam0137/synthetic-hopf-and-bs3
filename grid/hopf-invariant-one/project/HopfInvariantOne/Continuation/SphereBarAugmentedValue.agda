{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphereBarAugmentedValue where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Grade
import HopfInvariantOne.Continuation.SphereBarHeadOrientation as Orientation
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.FiveLayerBarPullback as Early
import HopfInvariantOne.Continuation.FourRowSingleAugmentation as Head
import HopfInvariantOne.Continuation.SphereBarRowsAlongMap as Pull
import HopfInvariantOne.Continuation.BarHeadSingleGenerator as Generator

module At (X : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s)
  (b w : ℕ) (room : w ≤ suc b) (range : Grading.Cutoffs)
  (tower : Six.Window.SphereTower (suc b) w room) where
  private
    u = suc b
    k = 6 + u
    P = suc k
    module A = Six.Window.Selected u w room tower
    module R = Real.SixLayerRealization A.actual
    module V = Rows.At b w room range tower
    module B = Head.At X i range w u room V.a4
    module M = Early.At X i
    module O = Orientation.At range k
    z = Generator.At.generator range
    K : Pointed₀ → ℕ → Type₀
    K Y d = coHomRed d ℤ/2 Y
  module Along (m : TowerSixMap M.early R.earlyTower) (choice : V.Comparison) where
    private module U = Pull.At.Along X i b w room range tower m choice
    value = B.value U.row U.prefix
    oriented : subst (K (X 0)) O.grade value ≡ coHomFun∙ P U.base-map (Sphere.Top.generator P)
    oriented = cong (subst (K (X 0)) O.grade) (U.computes 0 zero-≤ z)
      ∙ substCommSlice (K (Sphere.Top.S P)) (K (X 0)) (λ d → coHomFun∙ d U.base-map) O.grade
        (Grade.At.equivalence range k 0 .fst .fst z)
      ∙ cong (coHomFun∙ P U.base-map) O.oriented
