{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangCappedEvaluationDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; predℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Named
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.WangThirdReaderRegrade as Regrade
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Continuation.CappedNativeBarRow as Cap
import HopfInvariantOne.Continuation.CappedNativeSpherePrefix as Prefix
import HopfInvariantOne.Continuation.WangCappedSphereTop as Top

module At (b w r : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    i = Wang.At.target-degree r
    j = MP.twoPower (5 + r)
    d = i + j
    m = 2 + (b + CF.twoPower (4 + r))
    T : Six.Window.SphereTower (suc b) w room
    T = Sphere.Window.At.first (suc b) w room 5 , tail
    module S = Real.SixLayerRealization (Six.Window.Selected.actual (suc b) w room T) using (earlyTower)
    module V = Target.At b w room tail using (module Bar; from)
    module W = H.Construction (Shift.Window.target S.earlyTower m) using (Cycles; class)
    module B = Bar.In G.canonical d using (B)
    module L = Chain.Window.Row (suc b) w room G.canonical (T .snd .snd .snd .fst) using (ample)
    X = PointedArrow.Cofiber (TowerSix.i₃ S.earlyTower)
    H′ : ℕ → Type₀
    H′ n = coHomRed n ℤ/2 X
    rho = Regrade.align b r
  module From (choice : V.Bar.Comparison) (ok : i ≤ w) (within : d ≤ w) (x : W.Cycles .fst)
    (left : V.from choice r ok .fst (W.class x) ≡ Wang.At.expected r)
    (β : N.Cohomology.Cycles j 0 .fst) (right : N.Cohomology.class j 0 β ≡ Named.class (5 + r))
    (h : ℕ) (fit : w ≤ h) (split : h + j ≡ b) where
    private
      module P = Prefix.At.From b h j w split room fit G.canonical T (β .fst) (β .snd) choice using (row3)
      module C = Cap.At G.canonical j (β .fst) 3 (4 + h) (4 + b) w (cong (4 +_) split)
        (≤-trans fit ≤SumRight) L.ample X using (shift)
      module Q = Top.At.From b w r room tail choice ok within x left β right h fit split using (test)
    degree : 3 + (h + d) ≡ 2 + m
    degree = cong predℕ (sym (C.shift i)) ∙ cong (2 +_) rho
    abstract
      agrees : (e : 3 + (h + d) ≡ 2 + m) (z : B.B 4 .fst) →
        subst (λ n → H′ (2 + n)) e (P.row3 d within .fst z) ≡ Q.test z
      agrees e z = cong (λ p → subst H′ p val) (isSetℕ _ _ (cong (2 +_) e)
        (cong suc (sym (C.shift i)) ∙ cong (4 +_) rho)) ∙ substComposite H′ (cong suc (sym (C.shift i))) (cong (4 +_) rho) val
        where
        val : H′ (5 + (h + d))
        val = P.row3 d within .fst z
