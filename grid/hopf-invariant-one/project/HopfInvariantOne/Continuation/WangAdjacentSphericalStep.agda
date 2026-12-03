{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangAdjacentSphericalStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ; ≤-+ˡ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.WangWindowDegrees as Bounds
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Interval
import HopfInvariantOne.Geometry.WangCommonForwardValues as Values
import HopfInvariantOne.Geometry.WangCommonSphereWindow as Window
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Continuation.DyadicSphericalLiftExists as Lift
import HopfInvariantOne.Continuation.NamedSecondarySphericalCycle as Left
import HopfInvariantOne.Continuation.SphereStageHomogeneity as Hom
import HopfInvariantOne.Continuation.WangAdjacentNativeHypotheses as NativeValue
import HopfInvariantOne.Continuation.WangAdjacentProductWindow as Product
import HopfInvariantOne.Continuation.WangNativeProductDegrees as Degrees
import HopfInvariantOne.Continuation.WangQuarticBarCycle as Quartic
import HopfInvariantOne.Continuation.WangSlantRange as Slant
import HopfInvariantOne.Continuation.WangSphericalStepAtLift as Pair

module At (k n : ℕ) (degree : 2 + n ≡ CF.twoPower (5 + k)) (hs : HSpace (S₊∙ (suc n))) where
  private
    module W = Window.At n (5 + k) degree using (b; D; room; module WithHopf)
    module V = Values.At k n degree hs using (module On)
    b = W.b
    w = W.D
  module On (tail : W.WithHopf.Continuation hs) (choice : V.On.Comparison tail) (r : ℕ) (bound : suc r ≤ suc k) where
    private
      low = ≤-trans ≤-sucℕ bound
      fit : 4 + r ≤ 5 + k
      fit = ≤-+ˡ {k = 4} low
      module D = Degrees.At b b r (5 + k) fit using (left; left-fits; right-fits)
      module B = Bounds.Step r (5 + k) fit using (target; pair-target)
      module C = Bounds.Step (suc r) (5 + k) (≤-+ˡ {k = 4} bound) using (source)
      right-bound : CF.twoPower (5 + r) ≤ w
      right-bound = ≤-trans ≤-sucℕ D.right-fits
      module H = Slant.At.Shift n (5 + k) degree (MP.twoPower (5 + r)) C.source using (base; room; restores)
      module A = Product.At.On k n degree hs tail choice r bound using (Choices; choose; module Into)
      module R = NativeValue.At.On.Step k n degree hs tail choice r bound using (predecessor)
      module Z = Pair.At.On b w r W.room tail choice B.target B.pair-target right-bound D.right-fits
        H.base H.room H.restores using (module Into)
      module Q = Quartic.At G.canonical r using (detects)
      module Y = Lift.At b w W.room tail (CF.twoPower (5 + r)) right-bound using (module On)
      module T = Target.At b w W.room tail using (from)
      tower : Six.Window.SphereTower (suc b) w W.room
      tower = Tower.Window.At.first (suc b) w W.room 5 , tail
      module E = Real.SixLayerRealization (Six.Window.Selected.actual (suc b) w W.room tower) using (earlyTower; firstFive)
      module F = TowerSix E.earlyTower
      module H₂ = Hom.At E.firstFive using (second)
      module I = Interval.At F.i₂ F.i₁ H₂.second (suc D.left) using (strict; read)
      module S = Shift.Window.Differential E.earlyTower D.left using (module SH; module TH)
      module Earlier = Source.Window.In.Actual b w W.room (4 + r) D.left-fits tail using (generator)
      module L = Left.At.Strict b w W.room (4 + r) tail H₂.second using (module On)
      prev = V.On.From.values tail choice r low
      later = V.On.From.values tail choice (suc r) bound
    module From (previous : prev ≡ Wang.At.expected r) where
      private
        left-value : (l : S.SH.Cycles .fst) (named : S.SH.class l ≡ Earlier.generator)
          (x : πAb (2 + D.left) (fiber∙ I.strict) .fst) (read : πAbMap (2 + D.left) I.read .fst x ≡ l .fst) →
          T.from choice r B.target .fst (S.TH.class (L.On.cycle x)) ≡ Wang.At.expected r
        left-value l named x read = cong (T.from choice r B.target .fst)
          (L.On.From.represents x l read D.left-fits named D.left-fits) ∙ R.predecessor previous D.left-fits B.target
        contradiction : A.Choices → ⊥
        contradiction (target , bar , selected) = PT.rec isProp⊥ (λ { (e , l , right , ln , rn , lifts) →
          PT.rec isProp⊥ (λ { (x , y , z₄ , rx , ry , up , native-zero) →
            PT.rec isProp⊥ (λ σ → PT.rec isProp⊥ (λ { (z , closed , hit) →
              Z.Into.From.NamedLeft.Test.exclude (A.Into.tower target) e bar x y z₄ up right ry rn σ
                (left-value l ln x rx) z closed hit native-zero }) Q.detects) (Y.On.choose right) }) lifts }) selected
      abstract
        excludes : later ≡ AbGroupStr.0g (Wang.At.Target (suc r) .snd) → ⊥
        excludes killed = PT.rec isProp⊥ contradiction (A.choose killed)
