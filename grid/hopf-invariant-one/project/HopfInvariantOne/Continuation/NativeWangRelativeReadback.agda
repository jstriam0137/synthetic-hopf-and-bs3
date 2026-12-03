{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeWangRelativeReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.WangThirdReaderRegrade as Regrade
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.FiniteThirdShiftedWindow as Third
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Continuation.NativeThirdMilnorCycle as Read
import HopfInvariantOne.Continuation.PairingGradeTransport as Pair

module At (b w : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    u = suc b
    tower : Six.Window.SphereTower u w room
    tower = Sphere.Window.At.first u w room 5 , tail
    module S = Six.Window.Selected u w room tower
    module R = Real.SixLayerRealization S.actual
    module T = Third.At b w room G.canonical tower
    module V = Target.At b w room tail
    module W (d : ℕ) = Shift.Window R.earlyTower d
    module Z (d : ℕ) = H.Construction (W.target d)
  module From (choice : V.Bar.Comparison) (a : ℕ) (ok : Wang.At.target-degree a ≤ w) where
    private
      t = Wang.At.target-degree a
      n = u + t
      m = 2 + (b + CF.twoPower (4 + a))
      eq = Regrade.align b a
      module A = Rows.Window.On.Chosen b w room G.canonical tower choice
      module J = Read.At.From b w room G.canonical tower choice t ok
      module Q = N.Cohomology t 2
      reader : AbGroupHom (T.Target n) (Wang.At.Target a)
      reader = T.From.read choice t ok
      Maps : ℕ → Type₀
      Maps d = AbGroupHom (T.Target d) (Wang.At.Target a)
      Cycles : ℕ → Type₀
      Cycles d = Z.Cycles d .fst
      ε = TowerSix.i₃ R.earlyTower
      Coh : ℕ → Type₀
      Coh d = coHomRed (4 + d) ℤ/2 (PointedArrow.Cofiber ε)
      module P = Pair.At Coh Cycles (ℤ/2 .fst)
        (λ d v x → D.relative-evaluation (suc d) ε v .fst (x .fst))
      pull-class : ∀ {d} (p : n ≡ d) (x : Cycles d) →
        subst Maps p reader .fst (Z.class d x) ≡ reader .fst (Z.class n (subst Cycles (sym p) x))
      pull-class = J (λ d p → (x : Cycles d) → subst Maps p reader .fst (Z.class d x) ≡
          reader .fst (Z.class n (subst Cycles (sym p) x)))
        (λ x → cong (λ h → h .fst (Z.class n x)) (substRefl {B = Maps} reader)
          ∙ cong (λ y → reader .fst (Z.class n y)) (sym (substRefl {B = Cycles} x)))
    module On (x : Z.Cycles m .fst) where
      aligned : Cycles n
      aligned = subst Cycles (sym eq) x
      cycle : Q.Cycles .fst
      cycle = J.On.cycle aligned
      abstract
        native : V.from choice a ok .fst (Z.class m x) ≡ Q.class cycle
        native = cong (λ h → h .fst (Z.class m x)) (Regrade.At.move-computes b a T.Target (Wang.At.Target a) reader)
          ∙ pull-class eq x ∙ J.On.native aligned
        evaluates : (y : Bar.In.B G.canonical t 3 .fst) →
          G.In.At.comparison G.canonical 3 t .fst .fst (cycle .fst) .fst y ≡
          binary .fst .fst (D.relative-evaluation (suc n) (TowerSix.i₃ R.earlyTower) (A.v3 t ok .fst y) .fst (aligned .fst))
        evaluates = J.On.evaluates aligned
        on-original : (y : Bar.In.B G.canonical t 3 .fst) →
          G.In.At.comparison G.canonical 3 t .fst .fst (cycle .fst) .fst y ≡
          binary .fst .fst (D.relative-evaluation (suc m) ε
            (subst Coh eq (A.v3 t ok .fst y)) .fst (x .fst))
        on-original y = evaluates y ∙ sym (cong (binary .fst .fst) (P.natural eq (A.v3 t ok .fst y) x))
