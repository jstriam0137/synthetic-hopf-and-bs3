{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangAdjacentProductWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ; ≤-+ˡ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.WangCommonForwardValues as Values
import HopfInvariantOne.Geometry.WangCommonSphereWindow as Window
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Product
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.WangAdjacentNativeHypotheses as NativeValue
import HopfInvariantOne.Continuation.WangNativeLeftVanishing as Native
import HopfInvariantOne.Continuation.WangNativeProductDegrees as Degrees

module At (k n : ℕ) (degree : 2 + n ≡ CF.twoPower (5 + k)) (hs : HSpace (S₊∙ (suc n))) where
  private
    module W = Window.At n (5 + k) degree using (b; D; room; module WithHopf)
    module V = Values.At k n degree hs using (module On)
    b = W.b
    w = W.D
    p = b + (7 + suc b)
    module P = Product.At (suc b) (suc b) w W.room W.room using (room)
    module Source′ = Source.Window p w P.room using (Continuation; presentation)
  module On (tail : W.WithHopf.Continuation hs) (choice : V.On.Comparison tail)
    (r : ℕ) (bound : suc r ≤ suc k) where
    private
      fit : 4 + r ≤ 5 + k
      fit = ≤-+ˡ {k = 4} (≤-trans ≤-sucℕ bound)
      module D = Degrees.At b b r (5 + k) fit using (right-fits)
      module R = NativeValue.At.On.Step k n degree hs tail choice r bound using (successor)
      module N = Native.At.Factors b b r (5 + k) fit W.room W.room tail tail using (module Target)
      later = V.On.From.values tail choice (suc r) bound
    module Into (target : Source′.Continuation) where
      tower : Six.Window.SphereTower (suc p) w P.room
      tower = Tower.Window.At.first (suc p) w P.room 5 , target
      module Bar = Rows.At p w P.room G.canonical tower using (Comparison; comparison)
      module Cycles = N.Target tower using (WithLift; with-lift)

    Choices = Σ[ target ∈ Source′.Continuation ] (Into.Bar.Comparison target × Into.Cycles.WithLift target)
    abstract
      choose : later ≡ AbGroupStr.0g (Wang.At.Target (suc r) .snd) → PT.∥ Choices ∥₁
      choose zero-path = PT.rec PT.squash₁ (λ target →
        PT.map (λ bar → target , bar , Into.Cycles.with-lift target
          (R.successor zero-path (≤-trans ≤-sucℕ D.right-fits))) (Into.Bar.comparison target)) Source′.presentation
