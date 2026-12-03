{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductSphereWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc; zero-≤; ≤-+ˡ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Multiplication using (⋀S∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization; EMCoordinates)
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Bottom
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Selected
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Continuation.ProductVerticalConvolution as Vertical
import HopfInvariantOne.Continuation.ProductNativeWindow as Native

module At (b c w : ℕ) (r : w ≤ b) (q : w ≤ c) where
  private
    u = b + (7 + c)
    room : w ≤ u
    room = ≤-trans r ((7 + c) , +-comm (7 + c) b)
    module T = Selected.Window u w room
    A = Bottom.Factor.Continuation b w r
    B = Bottom.Factor.Continuation c w q
  module Factors (x : A) (y : B) where
    private
      module V = Vertical.At b c u w r q room x y
      module N = Native.At b c u w r q room x y
    Exact = V.L.E.W.AugmentationExact × V.L.E.W.HigherExact
    orientation : V.C 0 →∙ S₊∙ (7 + u)
    orientation = ⋀S∙ (7 + b) (7 + c)
    module From (e : Exact) (t : T.SphereTower) where
      private module I = N.Into t orientation (e .fst) (e .snd)
      private
        module L₃ = Stages.Window.Layer {base = u} {w = w} {room = room} (t .snd .snd .snd .snd .fst)
        module L₄ = Stages.Window.Layer {base = u} {w = w} {room = room} (t .snd .snd .snd .snd .snd .fst)
        positive : 1 ≤ u
        positive = ≤-trans (suc-≤-suc zero-≤) (≤SumRight {n = 7 + c} {k = b})
      degree₃ : (z : Fin (EMCoordinates.count L₃.L)) → 3 ≤ EMCoordinates.degree L₃.L z
      degree₃ z = ≤-trans (≤SumLeft {n = 3} {k = u}) (L₃.minimum z)
      degree₄ : (z : Fin (EMCoordinates.count L₄.L)) → 3 ≤ EMCoordinates.degree L₄.L z
      degree₄ z = ≤-trans (≤-+ˡ {k = 2} positive) (L₄.minimum z)
      Map = TowerSixMap N.local (Realization.tower I.realization)
      comparison : PT.∥ Map ∥₁
      comparison = I.native-comparison

  module ExactConvolutions (exact : (x : A) (y : B) → Factors.Exact x y) where
    Comparisons = Σ[ x ∈ A ] Σ[ y ∈ B ] Σ[ t ∈ T.SphereTower ] Factors.From.Map x y (exact x y) t
    comparison : PT.∥ Comparisons ∥₁
    comparison = PT.rec PT.squash₁ (λ x → PT.rec PT.squash₁ (λ y → PT.rec PT.squash₁
      (λ t → PT.map (λ h → x , y , t , h) (Factors.From.comparison x y (exact x y) t)) T.exists)
      (Sphere.Window.At.continuation c w q 5)) (Sphere.Window.At.continuation b w r 5)
