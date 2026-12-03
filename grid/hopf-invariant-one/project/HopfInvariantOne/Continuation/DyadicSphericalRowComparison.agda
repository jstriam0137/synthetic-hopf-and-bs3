{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.DyadicSphericalRowComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.LayerDifferentialCompatibility as Arrow
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.CanonicalSphereExternalRows as Factor
import HopfInvariantOne.Continuation.CappedNativeSpherePrefix as Capped
import HopfInvariantOne.Continuation.DyadicMilnorRightLift as Right
import HopfInvariantOne.Continuation.DyadicSlantedCappedAugmentation as Head
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.SlantedCappedRowComparison as Compare
import HopfInvariantOne.Continuation.SlantedWangBarLaws as Laws
import HopfInvariantOne.Continuation.SlantedWangBarRows as Slanted
import HopfInvariantOne.Continuation.SphericalRelativeCycleRepresentative as Null
import HopfInvariantOne.Continuation.SphericalStrictLiftRegrade as Lift
import HopfInvariantOne.Continuation.StaircaseSphericalChainMap as Chain

module At (b c w h j : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (restores : h + MP.twoPower j ≡ b)
  (small : w ≤ h) (s : Canonical.Factor.Continuation (suc b) w fits)
  (t : Canonical.Factor.Continuation (suc c) w fits′) (within : CF.twoPower j ≤ w) where
  private
    r = MP.twoPower j
    m′ = 2 + (c + CF.twoPower j)
    m = 2 + (c + r)
    p = b + (7 + suc c)
    F = Canonical.Factor.On.X (suc b) w fits s
    f = Canonical.Factor.On.step (suc b) w fits s
    Y = Canonical.Factor.On.X (suc c) w fits′ t
    g = Canonical.Factor.On.step (suc c) w fits′ t
    lt : Six.Window.SphereTower (suc b) w fits
    lt = Tower.Window.At.first (suc b) w fits 5 , s
    rt : Six.Window.SphereTower (suc c) w fits′
    rt = Tower.Window.At.first (suc c) w fits′ 5 , t
    module L = Lift.At (Real.SixLayerRealization.earlyTower (Six.Window.Selected.actual (suc c) w fits′ rt))
    module RC = Factor.At c w fits′ G.canonical t using (Comparison)
    module LC = Factor.At b w fits G.canonical s using (Comparison)
    module W = Window.At (suc b) (suc c) w fits fits′ using (room; module Into)
    module B (d : ℕ) = Bar.In G.canonical d using (B; boundary)
    ε = PointedArrow.quotient (f 3)
    K : ℕ → Type₀
    K a = coHomRed (2 + a) ℤ/2 (PointedArrow.Cofiber (f 3))
  module RightCycle (right : RC.Comparison) (x : L.Cycles m′) (σ : L.Lift m′ x) where
    private
      module D = Right.At.From.On c w fits′ t right j within x using (β; aligned; module FromLift)
      module R = D.FromLift.Chosen σ using (sphere; represents)
      module A = Capped.At b h r w restores fits small G.canonical lt (D.β .fst) (D.β .snd) using (ample; module From)
      module Z = Slanted.At b c w h r fits fits′ restores A.ample G.canonical s t using (module Into)
      module H = Head.At.RightCycle b c w h j fits fits′ restores small s t within right x σ using (module Into)
      module C = Compare.At b c w h r fits fits′ restores small G.canonical s t D.β using (module Into)
      module U = Laws.At b c w h r fits fits′ restores A.ample G.canonical s t using (module Into)
      module N = Null.At.On (g 2) (g 1) (suc m) (D.aligned .fst) (D.aligned .snd) using (chosen-null)
    module Into (tower : Six.Window.SphereTower (suc p) w W.room) where
      private
        module T = Rows.At p w W.room G.canonical tower using (Comparison)
        module V = W.Into s t tower using (OrientedExtension)
      module From (e : V.OrientedExtension) (v : T.Comparison) (left : LC.Comparison) where
        private
          module S = Z.Into.From tower e v R.sphere using (v₃)
          module P = A.From left using (row3)
          module Aug = H.Into.From tower e v left using (agrees)
          module M = C.Into.From tower e v R.sphere left using (module With)
        module On (d : ℕ) (ok : d ≤ w) (a : ℕ) (grade : 3 + (h + d) ≡ a)
          (absolute : πAb a (F 3) .fst) (z : B.B d 4 .fst) (closed : B.boundary d 3 .fst z ≡ AbGroupStr.0g (B.B d 3 .snd)) where
          private
            read : K a → ℤ/2 .fst
            read u = Ev.Evaluation.evaluate ℤ/2 a u .fst (πAbMap a ε .fst absolute)
            geometric = read (subst K grade (S.v₃ d ok .fst z))
            algebraic = read (subst K grade (P.row3 d ok .fst z))
            join-rows : Arrow.Differential.layer-differential (g 2) (g 1) ∘∙ R.sphere ≡ const∙ _ _ →
              geometric ≡ algebraic
            join-rows cycle = M.With.agrees B′.law₂ B′.law₁ B′.law₀ Aug.agrees d ok a grade absolute z closed
              where
              module Differential (l : ℕ) = Chain.At.Along F Y f g l (5 + m) R.sphere cycle using (commutes)
              module B′ = U.Into.From tower e v R.sphere Differential.commutes using (law₂; law₁; law₀)
          abstract
            agrees : geometric ≡ algebraic
            agrees = PT.rec (AbGroupStr.is-set (ℤ/2 .snd) _ _) join-rows (N.chosen-null R.sphere R.represents)
