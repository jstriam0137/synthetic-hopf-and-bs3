{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.UniformNativeRightZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
open import Cubical.Homotopy.Connected using (isConnectedComp)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization; EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (module StageConnectivity)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Strict
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Join
import HopfInvariantOne.Continuation.NativeCornerReadout as Product
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Smash
import HopfInvariantOne.Geometry.SphericalStaircaseSecondaryLift as Formula
import HopfInvariantOne.Continuation.FiniteStageGhostPairing as Ghost
import HopfInvariantOne.Continuation.SecondaryStrictRepresentative as Reps

module At {B T : Pointed₀} {L₀ L₁ L₂ L₃ L₄ K₀ K₁ K₂ K₃ K₄ : EMCoordinates}
  (source : Realization B L₀ L₁ L₂ L₃ L₄) (target : Realization T K₀ K₁ K₂ K₃ K₄)
  (X : Pointed₀) {A : Type₀} (f : typ X → A) (p n : ℕ)
  (b₃ : (i : Fin (EMCoordinates.count K₃)) → 3 ≤ EMCoordinates.degree K₃ i)
  (b₄ : (i : Fin (EMCoordinates.count K₄)) → 3 ≤ EMCoordinates.degree K₄ i) where
  private
    module S = Realization source
    module U = Realization target
    module I = Strict.At S.S₂.projection S.S₁.projection
      (stage-homogeneous {X = S.X₂} {L = L₂} S.observations₂) (suc n)
    Y = S.X₃
    g = I.h .fst
    q = 2 + n
    low = U.S₁.projection ∘∙ U.S₂.projection
    high = U.S₃.projection ∘∙ U.S₄.projection
    conn = isConnectedComp (U.S₃.projection .fst) (U.S₄.projection .fst) 3
      (StageConnectivity.projection-connected {X = U.X₃} {L = K₃} U.observations₃ 3 b₃)
      (StageConnectivity.projection-connected {X = U.X₄} {L = K₄} U.observations₄ 3 b₄) (pt U.X₃)
    module J = Join.Construction X Y f g using (actual; module N)
    module W = Shift.Window U.tower (suc (p + q)) using (module Differential; geometric-d₂)
    module H = W.Differential.TH
    module D = Shift.Window.Differential S.tower n

  module Along (m : J.N.P →∙ U.X₃) (h : J.N.Kar →∙ U.X₅)
    (square : m ∘∙ J.N.k ≡ high ∘∙ h)
    (product : Susp∙ (J.N.F ⋀ J.N.G) →∙ fiber∙ low)
    (triangle : F.projection low ∘∙ product ≡ m ∘∙ J.actual) where
    private
      module P = Product.At.To.Along X Y f g target b₃ b₄ m h square product triangle using (module On)
      hom₃ = stage-homogeneous {X = U.X₃} {L = K₃} U.observations₃
      module V = Formula.At.Corner X Y f g U.tower m h square conn hom₃ using (module Mixed)
      module M (x : πAb p J.N.F .fst) (y : πAb q J.N.G .fst) = P.On p q x y
        using (differential; product; left; right; right-mixed)
    module On (s : D.SH.Cycles .fst) (kills : Kills S.S₃.projection (2 + q)) where
      private module R = Reps.At.On source n s
      -- Choose a lift of the right cycle before supplying a left input.
      abstract
        with-lift : ((a : W.Differential.SH.Homology .fst) → W.geometric-d₂ .fst a ≡ H.Hg.0g) →
          D.d2 (D.SH.class s) ≡ D.TH.Hg.0g → PT.∥ Σ[ y ∈ πAb q J.N.G .fst ] Σ[ v ∈ πAb q S.X₄ .fst ]
          ((πAbMap q I.read .fst y ≡ s .fst) ×
           (πAbMap q (F.projection I.strict) .fst y ≡ πAbMap q S.S₃.projection .fst v) ×
           ((x : πAb p J.N.F .fst) → H.class (M.left x y) ≡ H.Hg.0g)) ∥₁
        with-lift adjacent killed = PT.map (λ { (y , v , read , projects) → y , v , read , projects , λ x →
          sym (H.Hg.+IdR (H.class (M.left x y)))
          ∙ cong (H.Hg._+_ (H.class (M.left x y))) (sym
             (cong H.class (H.cycle≡ {x = M.right x y} {y = H.Zg.0g}
                 (M.right-mixed x y
                 ∙ cong (Smash.Smash.pairing {A = J.N.F} {B = Y} {C = fiber∙ U.S₃.projection}
                      p q V.Mixed.right-mixed x) projects
                 ∙ Ghost.At.On.zero {A = J.N.F} {B = S.X₄} {C = Y} {X = U.X₃} {L = K₃}
                     U.observations₃ S.S₃.projection V.Mixed.right-mixed p q kills x v))
             ∙ IsGroupHom.pres1 (H.classHom .snd)))
          ∙ sym (M.differential x y) ∙ adjacent (M.product x y) }) (R.choose killed)

        vanishes : ((a : W.Differential.SH.Homology .fst) → W.geometric-d₂ .fst a ≡ H.Hg.0g) →
          D.d2 (D.SH.class s) ≡ D.TH.Hg.0g → PT.∥ Σ[ y ∈ πAb q J.N.G .fst ]
          ((πAbMap q I.read .fst y ≡ s .fst) ×
           ((x : πAb p J.N.F .fst) → H.class (M.left x y) ≡ H.Hg.0g)) ∥₁
        vanishes adjacent killed = PT.map (λ { (y , v , read , projects , all) → y , read , all })
          (with-lift adjacent killed)
