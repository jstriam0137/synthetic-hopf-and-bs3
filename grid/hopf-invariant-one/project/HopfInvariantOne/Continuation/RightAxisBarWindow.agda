{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.RightAxisBarWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomRedGr)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.BarHeadSingleGenerator as Head
import HopfInvariantOne.Continuation.ComposeTowerSixMaps as Compose
import HopfInvariantOne.Continuation.CanonicalRightAxisGhosts as Ghosts
import HopfInvariantOne.Continuation.RightAxisTower as Axis
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.ConvolutionBarHomotopyEvaluation as Test
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.SphereBarRowsAlongMap as Pull

module At (b c w : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    p = b + (7 + suc c)
    u = suc p
    module F = Canonical.Factor.On (suc b) w fits s
    module G = Canonical.Factor.On (suc c) w fits′ t
    module A = Axis.At F.X G.X F.step G.step 0 0
    module M = H.At A.X A.axis range w
    module Z = Ghosts.At b c w fits fits′ s t
    module HeadTest = Head.At.Into range w (λ r → coHomRedGr (7 + (u + r)) ℤ/2 (A.X 0))
    ε = PointedArrow.quotient (A.axis 0)
  module Into (room : w ≤ u) (tower : Six.Window.SphereTower u w room) where
    private
      module T = Rows.At p w room range tower
      module U = Six.Window.Selected u w room tower
      module R = Real.SixLayerRealization U.actual
      module P = Pull.At A.X A.axis p w room range tower
      a = M.up (M.up (M.up T.a4))
      k = 4 + u
      module E = Test.At A.X A.axis range w 0 k a
    module Along (m : TowerSixMap A.Target.early R.earlyTower) (choice : T.Comparison) where
      private
        axis-map = Compose.compose A.map m
        module V = P.Along axis-map choice
      row : M.Row 1 k a
      row = V.prefix .snd .snd .snd .snd .fst
      prefix : M.Lower 1 k a row
      prefix = V.prefix .snd .snd .snd .snd .snd .snd
      head-row = prefix .fst
      open V public using (computes; base-map)
      module With (v0 : M.Row 0 (suc k) (M.up a)) (v1 : M.Row 1 k a) (law : M.Law 0 k a v0 v1) where
        private
          augment : M.Row 0 (suc k) (M.up a) → HeadTest.Values
          augment y r b = compGroupHom (y r b) (coHomHom∙ (7 + (u + r)) ε)
          z = Head.At.generator range
        Calibrated = augment head-row 0 zero-≤ .fst z ≡ augment v0 0 zero-≤ .fst z
        module On (top : Calibrated) (r : ℕ) (ok : r ≤ w)
          (f : Full.Forms.G (PointedArrow.Cofiber (A.axis 1)) (6 + (u + r)) .fst) where
          private
            module R′ = E.Compare row v1 prefix (v0 , law , tt)
              (Z.next , Z.previous , Z.first , HeadTest.agree (augment head-row) (augment v0) top) r ok f
            module B = Bar.In range r
          open R′ public using (Incoming)
          agrees : Incoming → (x : B.B 1 .fst) → f .fst .fst (row r ok .fst x) ≡ f .fst .fst (v1 r ok .fst x)
          agrees incoming x = R′.agrees incoming x refl
