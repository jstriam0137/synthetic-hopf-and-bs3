{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphereBarRowsAlongMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Grade
import HopfInvariantOne.Geometry.TwoWindowBarAugmentation as Aug
import HopfInvariantOne.Geometry.SpecifiedLayerCochainMap as Layer
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.FiveLayerBarPullback as Pull
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Sphere

module At (X : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s)
  (b w : ℕ) (room : w ≤ suc b) (range : Grading.Cutoffs)
  (tower : Six.Window.SphereTower (suc b) w room) where
  private
    u = suc b
    module A = Six.Window.Selected u w room tower
    module R = Real.SixLayerRealization A.actual
    module Q = Pull.At X i
    module S = H.At X i range w
    module T = Sphere.At b w room range tower
    module Head = Aug.Window u w 4 room tower range
    module B (r : ℕ) = Bar.In range r
  module Along (m : TowerSixMap Q.early R.earlyTower) (choice : T.Comparison) where
    private
      module V = T.From choice
      module F = Q.Into R.earlyTower m range w
      module M = TowerSixMap m
      module E = Head.From (choice .fst)
      module L = Layer.Arrow (i 0) Head.arrow M.on₁ M.on₀ (sym M.square₀)
      K = 6 + u
      module HeadWords = Word.At range 0 K w Head.cap (PointedArrow.Cofiber Head.arrow)
      module HeadMap = F.P.AtRow 0 (5 + u) (S.up (S.up (S.up (S.up T.a4)))) F.A₀.map V.V.v0
    row : S.Row 4 (suc u) T.a4
    row = F.P.AtRow.values 4 (suc u) T.a4 F.A₄.map V.V.v4
    prefix : S.Lower 4 (suc u) T.a4 row
    prefix = F.P.rows 4 (suc u) T.a4 F.A₄.map F.maps V.V.v4 V.prefix
    head-row = HeadMap.values
    base-map = M.on₀
    computes : (r : ℕ) (bound : r ≤ w) (x : B.B r 0 .fst) →
      coHomFun∙ {G = ℤ/2} (suc (K + r)) (PointedArrow.quotient (i 0)) (head-row r bound .fst x)
      ≡ coHomFun∙ (suc (K + r)) base-map
        (Grade.At.equivalence range K r .fst .fst (B.augmentation r .fst (B.unit-leading r 0 .fst x)))
    computes r bound x = L.augmented d (V.V.v0 r bound .fst x)
      ∙ cong (coHomFun∙ d base-map) (cong (coHomFun∙ d E.ε) (cong (λ vals → vals r bound .fst x) V.V.v0-computes
        ∙ sym (HeadWords.In.on-unit E.values r bound x)) ∙ E.agrees r bound (B.unit-leading r 0 .fst x))
      where d = suc (K + r)
