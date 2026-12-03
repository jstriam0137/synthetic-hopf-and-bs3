{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphereFactorHead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.TwoWindowBarAugmentation as Aug
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Continuation.CanonicalSphereExternalRows as External
import HopfInvariantOne.Continuation.SphereBarHeadOrientation as Orientation
import HopfInvariantOne.Continuation.BarHeadSingleGenerator as Head

module At (b w : ℕ) (fits : w ≤ suc b) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) where
  private
    u = suc b
    k = 6 + u
    P = suc k
    module F = Canonical.Factor.On u w fits s
    module N = Tower.Window.At u w fits 5
    tower : Six.Window.SphereTower u w fits
    tower = N.first , s
    module T = Rows.Window.On b w fits range tower
    module C = Chain.Window u w fits range
    module E = External.At b w fits range s
    module O = Orientation.At range k
    module B = Bar.In range 0
    z = Head.At.generator range
    ε = PointedArrow.quotient (F.step 0)
    B₀ : ℕ → Type₀
    B₀ d = coHomRed d ℤ/2 (F.X 0)
  module From (choice : E.Comparison) where
    private
      module V = T.Chosen choice
      module R = C.Row.In.In (tower .fst) 0 V.v0 0 zero-≤
      module A = Aug.Window.From u w 4 fits tower range (choice .fst)
      module A′ = C.Row.In.In (tower .fst) 0 A.values 0 zero-≤
      module S = E.With choice
    first = coHomFun∙ (P + 0) ε (S.unit 0 0 zero-≤ .fst z)
    second = coHomFun∙ (P + 0) ε (S.full 0 0 zero-≤ .fst (B.unit-leading 0 .fst z))
    unit-oriented : subst B₀ O.grade first ≡ Sphere.Top.generator P
    unit-oriented = cong (subst B₀ O.grade) (cong (coHomFun∙ (P + 0) ε)
      (cong (λ vals → vals 0 zero-≤ .fst z) V.v0-computes ∙ sym (A′.on-unit z))
      ∙ A.agrees 0 zero-≤ (B.unit-leading 0 .fst z)) ∙ O.oriented
    full-oriented : subst B₀ O.grade second ≡ Sphere.Top.generator P
    full-oriented = cong (subst B₀ O.grade) (cong (coHomFun∙ (P + 0) ε) (R.on-unit z)) ∙ unit-oriented
