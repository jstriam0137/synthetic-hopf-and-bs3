{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangCappedSphereTop where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Generator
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
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Continuation.CappedNativeBarRow as Cap
import HopfInvariantOne.Continuation.CappedNativeSpherePrefix as Prefix
import HopfInvariantOne.Continuation.NativeWangRelativeReadback as Read
import HopfInvariantOne.Continuation.WangRightCapDetection as Detect
import HopfInvariantOne.Continuation.WangQuarticBarCycle as Quartic

module At (b w r : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    u = suc b
    range = G.canonical
    tower : Six.Window.SphereTower u w room
    tower = Sphere.Window.At.first u w room 5 , tail
    module S = Six.Window.Selected u w room tower
    module R = Real.SixLayerRealization S.actual
    module V = Target.At b w room tail
    module L = Chain.Window.Row u w room range (tower .snd .snd .snd .fst)
    module W = Wang.At r
    i = W.target-degree
    j = MP.twoPower (5 + r)
    d = i + j
    n = u + i
    m = 2 + (b + CF.twoPower (4 + r))
    module B = Bar.In range d
    module Q = N.Cohomology j 0
    module Z = H.Construction (Shift.Window.target R.earlyTower m)
    module Four = Quartic.At range r
    ε = TowerSix.i₃ R.earlyTower
    X = PointedArrow.Cofiber ε
    K A : ℕ → Type₀
    K q = coHomRed (suc q) ℤ/2 X
    A q = coHomRed (4 + q) ℤ/2 X
    q₀ = Regrade.align b r
  module From (choice : V.Bar.Comparison) (ok : i ≤ w) (within : d ≤ w) (x : Z.Cycles .fst)
    (left : V.from choice r ok .fst (Z.class x) ≡ W.expected)
    (β : Q.Cycles .fst) (right : Q.class β ≡ Generator.class (5 + r))
    (k : ℕ) (fits : w ≤ k) (split : k + j ≡ b) where
    private
      module V₃ = Rows.Window.On.Chosen b w room range tower choice
      module T = Read.At.From.On b w room tail choice r ok x
      module G₃ = Prefix.At b k j w split room fits range tower (β .fst) (β .snd)
      module U = G₃.From choice
      small : w ≤ 4 + k
      small = ≤-trans fits (≤SumRight {n = k} {k = 4})
      module C = Cap.At range j (β .fst) 3 (4 + k) (4 + b) w (cong (4 +_) split) small L.ample X
      module Row = C.From V₃.v3
    test : B.B 4 .fst → A m
    test z = subst A q₀ (subst K (sym (C.shift i)) (U.row3 d within .fst z))
    module On (z : B.B 4 .fst) (closed : B.boundary 3 .fst z ≡ AbGroupStr.0g (B.B 3 .snd))
      (hit : Four.character .fst z ≡ true) where
      private
        module P = Detect.At.On range r z closed hit T.cycle β
        selected : subst K (sym (C.shift i)) (U.row3 d within .fst z) ≡ V₃.v3 i ok .fst P.capped
        selected = cong (subst K (sym (C.shift i))) (cong (λ vals → vals within .fst z) (Row.values-above i))
          ∙ subst⁻Subst K (C.shift i) (V₃.v3 i (C.fits i within) .fst P.capped)
          ∙ cong (λ h → V₃.v3 i h .fst P.capped) (isProp≤ (C.fits i within) ok)
      abstract
        nonzero : binary .fst .fst (D.relative-evaluation (suc m) ε (test z) .fst (x .fst)) ≡ true
        nonzero = cong (λ v → binary .fst .fst (D.relative-evaluation (suc m) ε (subst A q₀ v) .fst (x .fst))) selected
          ∙ sym (T.on-original P.capped) ∙ P.detects (sym T.native ∙ left) right
