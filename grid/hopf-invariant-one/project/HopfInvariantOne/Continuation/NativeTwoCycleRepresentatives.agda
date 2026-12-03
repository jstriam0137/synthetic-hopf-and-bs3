{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeTwoCycleRepresentatives where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization; EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Strict
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Join
import HopfInvariantOne.Continuation.NativeOneSidedProduct as One
import HopfInvariantOne.Continuation.UniformNativeRightZero as All

module At {A B C : Pointed₀}
  {L₀ L₁ L₂ L₃ L₄ R₀ R₁ R₂ R₃ R₄ K₀ K₁ K₂ K₃ K₄ : EMCoordinates}
  (left : Realization A L₀ L₁ L₂ L₃ L₄) (right : Realization B R₀ R₁ R₂ R₃ R₄)
  (target : Realization C K₀ K₁ K₂ K₃ K₄) (a b : ℕ)
  (b₃ : (i : Fin (EMCoordinates.count K₃)) → 3 ≤ EMCoordinates.degree K₃ i)
  (b₄ : (i : Fin (EMCoordinates.count K₄)) → 3 ≤ EMCoordinates.degree K₄ i) where
  private
    module L = Realization left
    module R = Realization right
    module U = Realization target
    module SL = Strict.At L.S₂.projection L.S₁.projection
      (stage-homogeneous {X = L.X₂} {L = L₂} L.observations₂) (suc a)
    module SR = Strict.At R.S₂.projection R.S₁.projection
      (stage-homogeneous {X = R.X₂} {L = R₂} R.observations₂) (suc b)
    p = 2 + a
    q = 2 + b
    module J = Join.Construction L.X₃ R.X₃ (SL.h .fst) (SR.h .fst) using (actual; module N)
    module W = Shift.Window U.tower (suc (p + q)) using (module Differential; geometric-d₂)
    module LX = Shift.Window.Differential L.tower a using (module SH)
    module RY = Shift.Window.Differential R.tower b using (module SH; module TH; d2)
    low = U.S₁.projection ∘∙ U.S₂.projection
    high = U.S₃.projection ∘∙ U.S₄.projection
  module Along (m : J.N.P →∙ U.X₃) (h : J.N.Kar →∙ U.X₅)
    (square : m ∘∙ J.N.k ≡ high ∘∙ h)
    (product : Susp∙ (J.N.F ⋀ J.N.G) →∙ fiber∙ low)
    (triangle : Fiber.projection low ∘∙ product ≡ m ∘∙ J.actual) where
    private module O = One.At.Along right target L.X₃ (SL.h .fst) p b b₃ b₄ m h square product triangle using (module On)

    private module U₀ = All.At.Along right target L.X₃ (SL.h .fst) p b b₃ b₄ m h square product triangle using (module On)

    module Cycles (l : LX.SH.Cycles .fst) (r : RY.SH.Cycles .fst) (kill : Kills R.S₃.projection (2 + q)) where
      Representatives = PT.∥ Σ[ x ∈ πAb p J.N.F .fst ] Σ[ y ∈ πAb q J.N.G .fst ]
        ((πAbMap p SL.read .fst x ≡ l .fst) × (πAbMap q SR.read .fst y ≡ r .fst) ×
         (O.On.left-class x r kill y ≡ W.Differential.TH.Hg.0g)) ∥₁
      choose : ((v : W.Differential.SH.Homology .fst) → W.geometric-d₂ .fst v ≡ W.Differential.TH.Hg.0g) →
        RY.d2 (RY.SH.class r) ≡ RY.TH.Hg.0g → Representatives
      choose vanish rhs = PT.rec PT.squash₁ (λ { (x , readL) → PT.map
        (λ { (y , readR , arm) → x , y , readL , readR , arm })
        (O.On.vanishes x r kill vanish rhs) }) (SL.On.lifts (l .fst) (l .snd))

      WithLift = PT.∥ Σ[ x ∈ πAb p J.N.F .fst ] Σ[ y ∈ πAb q J.N.G .fst ] Σ[ v ∈ πAb q R.X₄ .fst ]
        ((πAbMap p SL.read .fst x ≡ l .fst) × (πAbMap q SR.read .fst y ≡ r .fst) ×
         (πAbMap q (Fiber.projection SR.strict) .fst y ≡ πAbMap q R.S₃.projection .fst v) ×
         (O.On.left-class x r kill y ≡ W.Differential.TH.Hg.0g)) ∥₁
      with-lift : ((v : W.Differential.SH.Homology .fst) → W.geometric-d₂ .fst v ≡ W.Differential.TH.Hg.0g) →
        RY.d2 (RY.SH.class r) ≡ RY.TH.Hg.0g → WithLift
      with-lift vanish rhs = PT.rec PT.squash₁ (λ { (x , readL) → PT.map
        (λ { (y , v , readR , absolute , all) → x , y , v , readL , readR , absolute , all x })
        (U₀.On.with-lift r kill vanish rhs) }) (SL.On.lifts (l .fst) (l .snd))
