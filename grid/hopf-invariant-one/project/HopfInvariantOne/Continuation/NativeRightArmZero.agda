{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeRightArmZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization; EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Strict
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Smash
import HopfInvariantOne.Geometry.SphericalStaircaseSecondaryLift as Formula
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Join
import HopfInvariantOne.Continuation.FiniteStageGhostPairing as Ghost
import HopfInvariantOne.Continuation.SecondaryStrictRepresentative as Reps

module At {B T : Pointed₀} {L₀ L₁ L₂ L₃ L₄ K₀ K₁ K₂ K₃ K₄ : EMCoordinates}
  (source : Realization B L₀ L₁ L₂ L₃ L₄) (target : Realization T K₀ K₁ K₂ K₃ K₄)
  (X : Pointed₀) {A : Type₀} (f : typ X → A) (p n : ℕ) where
  private
    module S = Realization source
    module U = Realization target
    Y = S.X₃
    h₂ = stage-homogeneous {X = S.X₂} {L = L₂} S.observations₂
    module I = Strict.At S.S₂.projection S.S₁.projection h₂ (suc n)
    g = I.h .fst
    module J = Join.Construction X Y f g using (module N)
    high = U.S₃.projection ∘∙ U.S₄.projection
    h₃ = stage-homogeneous {X = U.X₃} {L = K₃} U.observations₃
    q = 2 + n
    module D = Shift.Window.Differential S.tower n

  module Corner (m : J.N.P →∙ U.X₃) (h : J.N.Kar →∙ U.X₅)
    (square : m ∘∙ J.N.k ≡ high ∘∙ h)
    (conn : isConnected 3 (typ (fiber∙ high))) where
    private
      module V = Formula.At.Corner X Y f g U.tower m h square conn h₃ using (module On; module Mixed)
      module Z = AbGroupStr (πAb ((2 + p) + q) (fiber∙ U.S₃.projection) .snd)
    module On (x : πAb p J.N.F .fst) (s : D.SH.Cycles .fst)
      (kills : Kills S.S₃.projection (2 + q)) where
      private
        module R = Reps.At.On source n s
        module Arm (y : πAb q J.N.G .fst) = V.On p q x y using (right; right-mixed)

      -- The actual right relative cycle has underlying value zero, already
      -- before quotienting by boundaries or applying any Milnor reader.
      choose : R.P.L.Vanishes → PT.∥ Σ[ y ∈ πAb q J.N.G .fst ]
        ((πAbMap q I.read .fst y ≡ s .fst) × (Arm.right y .fst ≡ Z.0g)) ∥₁
      choose killed = PT.map (λ { (y , v , short , absolute) → y , short ,
        (Arm.right-mixed y
        ∙ cong (Smash.Smash.pairing {A = J.N.F} {B = Y} {C = fiber∙ U.S₃.projection}
              p q V.Mixed.right-mixed x) absolute
        ∙ Ghost.At.On.zero {A = J.N.F} {B = S.X₄} {C = Y} {X = U.X₃} {L = K₃} U.observations₃
            S.S₃.projection V.Mixed.right-mixed p q kills x v) }) (R.choose killed)
