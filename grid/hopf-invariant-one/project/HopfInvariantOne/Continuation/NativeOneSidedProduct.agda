{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeOneSidedProduct where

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
import HopfInvariantOne.Continuation.NativeRightArmZero as Right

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
      module R = Right.At.Corner source target X f p n m h square conn using (module On)
    module On (x : πAb p J.N.F .fst) (s : D.SH.Cycles .fst) (kills : Kills S.S₃.projection (2 + q)) where
      private module M (y : πAb q J.N.G .fst) = P.On p q x y using (differential; product; left; right)
      -- The projected representative still represents s. The remaining
      -- product comparisons need only determine the input and the left arm.
      computes : D.d2 (D.SH.class s) ≡ D.TH.Hg.0g → PT.∥ Σ[ y ∈ πAb q J.N.G .fst ]
        ((πAbMap q I.read .fst y ≡ s .fst) ×
         (W.geometric-d₂ .fst (M.product y) ≡ H.class (M.left y))) ∥₁
      computes zero-d₂ = PT.map (λ { (y , eq , right-zero) → y , eq ,
        (M.differential y ∙ cong (H.Hg._+_ (H.class (M.left y)))
            (cong H.class (H.cycle≡ {x = M.right y} {y = H.Zg.0g} right-zero)
              ∙ IsGroupHom.pres1 (H.classHom .snd))
          ∙ H.Hg.+IdR (H.class (M.left y))) }) (R.On.choose x s kills zero-d₂)

      left-class : πAb q J.N.G .fst → H.Homology .fst
      left-class y = H.class (M.left y)

      Vanishing = PT.∥ Σ[ y ∈ πAb q J.N.G .fst ]
        ((πAbMap q I.read .fst y ≡ s .fst) × (left-class y ≡ H.Hg.0g)) ∥₁

      vanishes : ((u : W.Differential.SH.Homology .fst) → W.geometric-d₂ .fst u ≡ H.Hg.0g) →
        D.d2 (D.SH.class s) ≡ D.TH.Hg.0g → Vanishing
      vanishes adjacent killed = PT.map (λ { (y , eq , p) →
        y , eq , sym p ∙ adjacent (M.product y) }) (computes killed)
