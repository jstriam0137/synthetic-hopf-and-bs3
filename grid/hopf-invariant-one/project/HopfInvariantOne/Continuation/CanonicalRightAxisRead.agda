{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalRightAxisRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.Pointed.Properties as Pointed
open import Cubical.Foundations.Transport using (subst⁻; subst⁻Subst)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.ComposeTowerSixMaps as Compose
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.RightAxisTower as Axis
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.SphereBarAugmentedValue as Geometric
import HopfInvariantOne.Continuation.SphereAxisAugmentation as Aug
import HopfInvariantOne.Continuation.CanonicalSphereExternalRows as FactorRows
import HopfInvariantOne.Continuation.SphereFactorHead as Factor
import HopfInvariantOne.Continuation.SphericalSlantOrientation as Orientation
import HopfInvariantOne.Continuation.BarHeadSingleGenerator as Head
import HopfInvariantOne.Continuation.CanonicalSuspendedBarPair as Pair
import HopfInvariantOne.Continuation.RightAxisBarWindow as AxisComparison

module At (b c w : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    P = 8 + b
    Q = 8 + c
    p = b + (7 + suc c)
    u = suc p
    n = 7 + u
    module F = Canonical.Factor.On (suc b) w fits s
    module G = Canonical.Factor.On (suc c) w fits′ t
    module A = Axis.At F.X G.X F.step G.step 0 0
    module M = H.At A.X A.axis range w
    module W = Window.At (suc b) (suc c) w fits fits′
    module R = FactorRows.At c w fits′ range t
    module C = Pair.At b c w fits fits′ range s t
    module O = Orientation.At (6 + b) (6 + c)
    K : ℕ → Type₀
    K d = coHomRed d ℤ/2 (A.X 0)
    z = Head.At.generator range
    δ = cong suc (+-zero (6 + u))
    α = cong suc (+-zero (7 + c))
    β = +-suc P (6 + (suc c + 0)) ∙ cong suc (C.grade 0)
    ε = PointedArrow.quotient (A.axis 0)
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module T = Rows.At p w W.room range tower
      module E = W.Into s t tower
      a = M.up (M.up (M.up T.a4))
      module J = AxisComparison.At.Into b c w fits fits′ range s t W.room tower
    module From (e : E.OrientedExtension) (v : T.Comparison) (right : R.Comparison) where
      private
        m = e .fst
        module V = Geometric.At.Along A.X A.axis p w W.room range tower (Compose.compose A.map m) v
        module S = C.From right a
        module B = J.Along.With m v S.v₀ S.v₁ S.law
        module Y = Factor.At.From c w fits′ range t right
        module Z = Aug.At (F.X 0) P (Sphere.Top.generator P) (G.step 0) (Q + 0) Q (n + 0) β δ α
        g = TowerSixMap.on₀ m
        geom : subst K δ V.value ≡ O.orientation
        geom = V.oriented ∙ cong (λ h → coHomFun∙ n h (Sphere.Top.generator n)) (Pointed.∘∙-idˡ g ∙ e .snd .fst)
        value = coHomFun∙ (n + 0) ε (S.v₀ 0 zero-≤ .fst z)
        ext : subst K δ value ≡ O.orientation
        ext = Z.oriented (R.With.unit right 0 0 zero-≤ .fst z)
          ∙ cong (Cross.At.cross (F.X 0) (G.X 0) P Q (Sphere.Top.generator P)) Y.unit-oriented ∙ sym O.cross
        top : B.Calibrated
        top = sym (subst⁻Subst K δ V.value) ∙ cong (subst⁻ K δ) (geom ∙ sym ext) ∙ subst⁻Subst K δ value
      module On = B.On top
